//! Eager Balanced Corner Automaton (`EagerCorner`) low-memory solver for binary Chvatal-Sankoff
//! lower bounds.
//!
//! State: canonical balanced L-corner `(x, y, dv, dh)` of width `W = 2*w` (`popcount(dv) == popcount(dh)`),
//! canonicalized under Klein-4 symmetry (`(x,y,dv,dh) ~ (~x,~y,dv,dh) ~ (y,x,dh,dv) ~ (~y,~x,dh,dv)`)
//! plus two-sided `Lead1s` dead-letter erasure.
//!
//! Moves from a balanced choice state (`sh == sv`):
//!   * `DOWN` (mv = 0) and `RIGHT` (mv = 1).
//!   * For branch `b in {0, 1}`, step 1 runs the bit-parallel Myers LCS row update along the opposite leg.
//!   * If the dropped tail step is `0`, balance is preserved immediately (`L = 0`, weight `1`, reward `0`).
//!   * If the dropped tail step is `1`, balance is restored by a deterministic chain of `L = ctz(ndh) + 1`
//!     forced moves on the opposite side (`2^L` leaves, total weight `1 + L`, total reward `1`).
//!
//! Storage (`~4.5 B / choice state` at `VBITS = 24`, `W = 24`):
//!   * External partitioned BFS builds the sorted canonical state set in `< 6 GB` RAM even at `W = 24`.
//!   * Dense-bucket Global Elias-Fano index (`~1.62 B / state` at `W = 24`, O(1) lookup).
//!   * Bit-packed `VBITS`-bit potentials (`3.0 B / state` at `VBITS = 24`) with per-popcount offsets `G[sh]`.
//!   * In-place Gauss-Seidel (Phase 1 coarse -> refine -> Phase 2 fine -> Phase 3 repair) followed by a
//!     read-only exact integer `best_r` certification pass (with `nostart == 0` and `dead == 0`).
//!
//! Usage:
//!   corner-mem W_HALF [LOG2_S=30] [TOL=1e-8]
//!   (where W_HALF = w, so total diagonal band width is W = 2 * w; e.g., w=10 -> W=20, w=12 -> W=24)
//!
//! Env vars:
//!   THREADS=n      thread count (default: all)
//!   VBITS=w        value bits, 16..=32 (default: 24)
//!   MAXIT=n        max sweeps per invocation (default: 400)
//!   WORK_DIR=dir   scratch directory for partitioned BFS temp files (default: /tmp/corner_bfs_w{w})
//!   PARTS=p        power-of-two BFS partitions (default: auto: 1 for w<=9, 16 for w=10, 32 for w=11, 128 for w>=12)
//!   INDEX=file     load Elias-Fano index from `file` if it exists, otherwise save after BFS
//!   CKPT=file      resume potential from `file` if it exists; save on MAXIT or phase finish
//!   CERT=file      write compact self-contained `.ecert` file for `corner_checker`
//!   COUNT_ONLY=1   stop after BFS + building (and optionally saving) the Elias-Fano index
//!   SELFTEST=1     run built-in unit tests and exit

use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering::Relaxed};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

const INDEX_MAGIC: u64 = 0x434f524e_49445831; // "CORNIDX1"
const CKPT_MAGIC: u64  = 0x434f524e_434b5031; // "CORNCKP1"
const CERT_MAGIC: u64  = 0x434f524e_43525431; // "CORNCRT1"

fn threads() -> usize {
    std::env::var("THREADS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| thread::available_parallelism().map(|n| n.get()).unwrap_or(1))
        .max(1)
}

fn par_chunks<T: Send>(n: usize, grain: usize, f: impl Fn(usize, usize) -> T + Sync) -> Vec<T> {
    let nt = threads();
    let chunk = grain.max(1);
    let next = AtomicU64::new(0);
    thread::scope(|s| {
        let mut hs = Vec::with_capacity(nt);
        for _ in 0..nt {
            let next = &next;
            let f = &f;
            hs.push(s.spawn(move || {
                let mut out = Vec::new();
                loop {
                    let lo = next.fetch_add(chunk as u64, Relaxed) as usize;
                    if lo >= n { break; }
                    let hi = (lo + chunk).min(n);
                    out.push(f(lo, hi));
                }
                out
            }));
        }
        let mut all = Vec::new();
        for h in hs { all.extend(h.join().unwrap()); }
        all
    })
}

fn peak_rss_kb() -> u64 {
    fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM"))
                .and_then(|l| l.split_whitespace().nth(1)?.parse().ok())
        })
        .unwrap_or(0)
}

fn rate_str(r: i64, s: i64) -> String {
    let sign = if r < 0 { "-" } else { "" };
    let q = (2u128 * r.unsigned_abs() as u128 * 1_000_000_000u128) / (s as u128);
    format!("{sign}{}.{:09}", q / 1_000_000_000, q % 1_000_000_000)
}

fn write_atomic(path: &str, body: impl FnOnce(&mut BufWriter<File>)) {
    let tmp = format!("{path}.tmp");
    let mut f = BufWriter::with_capacity(1 << 22, File::create(&tmp).unwrap());
    body(&mut f);
    f.flush().unwrap();
    f.into_inner().unwrap().sync_all().unwrap();
    fs::rename(&tmp, path).unwrap();
}

// ============================================================================
// Corner Geometry & Bit-Parallel DP
// ============================================================================

struct Geo {
    w: u32,
    mask: u32,
    sc: u32,        // w + 1
    m_arms: u32,    // C(2w, w)
    rk: Vec<u16>,   // rk[d] = rank of d among w-bit words of popcount(d)
    pop: Vec<u8>,   // pop[d] = popcount(d)
    base: Vec<u32>, // base[k] = sum_{j < k} C(w, j)^2
    ck: Vec<u32>,   // ck[k] = C(w, k)
    unrk_by_k: Vec<Vec<u16>>, // unrk_by_k[k][r] = d
}

impl Geo {
    fn new(w: u32) -> Self {
        assert!((2..=13).contains(&w), "w must be in 2..=13 (pack_key uses 24-bit arm_rank)");
        let n = 1usize << w;
        let mut rk = vec![0u16; n];
        let mut pop = vec![0u8; n];
        let mut unrk_by_k = vec![Vec::<u16>::new(); (w + 1) as usize];
        for d in 0..n {
            let k = d.count_ones() as usize;
            pop[d] = k as u8;
            rk[d] = unrk_by_k[k].len() as u16;
            unrk_by_k[k].push(d as u16);
        }
        let mut ck = Vec::with_capacity((w + 1) as usize);
        let mut base = Vec::with_capacity((w + 1) as usize);
        let mut acc = 0u32;
        for k in 0..=(w as usize) {
            let c = unrk_by_k[k].len() as u32;
            base.push(acc);
            ck.push(c);
            acc += c * c;
        }
        Geo {
            w,
            mask: (1u32 << w) - 1,
            sc: w + 1,
            m_arms: acc,
            rk,
            pop,
            base,
            ck,
            unrk_by_k,
        }
    }

    #[inline(always)]
    fn arm_rank(&self, dv: u32, dh: u32) -> u32 {
        let k = unsafe { *self.pop.get_unchecked(dv as usize) } as usize;
        debug_assert_eq!(k, self.pop[dh as usize] as usize);
        unsafe {
            *self.base.get_unchecked(k)
                + (*self.rk.get_unchecked(dv as usize) as u32) * (*self.ck.get_unchecked(k))
                + (*self.rk.get_unchecked(dh as usize) as u32)
        }
    }

    #[inline(always)]
    fn unrank_arm(&self, rank: u32) -> (u32, u32, usize) {
        // Binary search / small linear scan over w+1 <= 15 entries
        let mut k = 0usize;
        while k + 1 <= self.w as usize && self.base[k + 1] <= rank {
            k += 1;
        }
        let rem = rank - self.base[k];
        let c = self.ck[k];
        let rv = (rem / c) as usize;
        let rh = (rem % c) as usize;
        (self.unrk_by_k[k][rv] as u32, self.unrk_by_k[k][rh] as u32, k)
    }

    /// Bit-parallel Myers LCS DP row update (LSB = index 0 near BL/TR, MSB = index w-1 near C).
    #[inline(always)]
    fn row_step(&self, letter: u32, t: u32, d: u32) -> (u32, u32) {
        let m = (if letter != 0 { t } else { !t }) & self.mask;
        let v = (!d) & self.mask;
        let x = v & m;
        let y = v + x;
        let new_v = (y | (v - x)) & self.mask;
        let new_d = (!new_v) & self.mask;
        let dc = (y >> self.w) & 1;
        (new_d, dc)
    }

    #[inline(always)]
    fn lead1s_mask(&self, d: u32) -> u32 {
        let inv = (!d) & (self.mask | (self.mask + 1));
        let k = inv.trailing_zeros();
        ((1u32 << k) - 1) & self.mask
    }

    #[inline(always)]
    fn pack_canon(&self, x: u32, y: u32, dv: u32, dh: u32) -> (u32, u32) {
        let w = self.w;
        let mask = self.mask;
        let lx = self.lead1s_mask(dv);
        let ly = self.lead1s_mask(dh);
        let x0 = x & !lx;
        let y0 = y & !ly;
        let x1 = (x ^ mask) & !lx;
        let y1 = (y ^ mask) & !ly;
        let p = |a: u32, b: u32, c: u32, d: u32| -> u64 {
            ((a as u64) << (3 * w)) | ((b as u64) << (2 * w)) | ((c as u64) << w) | (d as u64)
        };
        let best = p(x0, y0, dv, dh)
            .min(p(x1, y1, dv, dh))
            .min(p(y0, x0, dh, dv))
            .min(p(y1, x1, dh, dv));
        let bk = (best >> (2 * w)) as u32;
        let bdv = ((best >> w) as u32) & mask;
        let bdh = (best as u32) & mask;
        (bk, self.arm_rank(bdv, bdh))
    }

    /// Execute forced RIGHT chain of length `rem` from `(x, y, dv, dh)`, invoking `emit(bk, arm_rank)` at each leaf.
    #[inline(always)]
    fn forced_right_chain<F: FnMut(u32, u32)>(&self, x: u32, y: u32, dv: u32, dh: u32, rem: u32, emit: &mut F) {
        if rem == 0 {
            let (bk, ar) = self.pack_canon(x, y, dv, dh);
            emit(bk, ar);
            return;
        }
        let w1 = self.w - 1;
        // nb = 0
        let (ndv0, dc0) = self.row_step(0, x, dv);
        let ndh0 = (dh >> 1) | (dc0 << w1);
        let yn0 = y >> 1;
        self.forced_right_chain(x, yn0, ndv0, ndh0, rem - 1, emit);
        // nb = 1
        let (ndv1, dc1) = self.row_step(1, x, dv);
        let ndh1 = (dh >> 1) | (dc1 << w1);
        let yn1 = (y >> 1) | (1u32 << w1);
        self.forced_right_chain(x, yn1, ndv1, ndh1, rem - 1, emit);
    }

    /// Execute macro-move `mv` (`0 = DOWN`, `1 = RIGHT`) from choice state `(x, y, dv, dh)`.
    /// Returns `(L0, L1, rew)` and calls `on_leaf(branch, bk, arm_rank)` for every leaf.
    #[inline(always)]
    fn macro_move<F: FnMut(usize, u32, u32)>(
        &self,
        mut x: u32,
        mut y: u32,
        mut dv: u32,
        mut dh: u32,
        mv: usize,
        mut on_leaf: F,
    ) -> (u32, u32, u32) {
        if mv == 1 {
            std::mem::swap(&mut x, &mut y);
            std::mem::swap(&mut dv, &mut dh);
        }
        let dv0 = dv & 1;
        let w1 = self.w - 1;
        let mut ls = [0u32; 2];
        for b in 0..2u32 {
            let (ndh, dc) = self.row_step(b, y, dh);
            let ndv = (dv >> 1) | (dc << w1);
            let xn = (x >> 1) | (b << w1);
            let l = if dv0 != 0 { ndh.trailing_zeros() + 1 } else { 0 };
            ls[b as usize] = l;
            let br = b as usize;
            self.forced_right_chain(xn, y, ndv, ndh, l, &mut |bk, ar| on_leaf(br, bk, ar));
        }
        (ls[0], ls[1], dv0)
    }
}

// ============================================================================
// Dense-Bucket Global Elias-Fano Index (`~1.62 B / state` at W = 24)
// ============================================================================

struct EfIndex {
    w: u32,
    n: u64,
    m_arms: u32,
    n_nonempty: u32,
    ef_l: u32,
    bk_map: Vec<u32>,    // length 1 << (2*w); u32::MAX if empty, else dense bucket id
    dense_bk: Vec<u32>,  // length n_nonempty; dense_bk[d] = original bk
    dense_off: Vec<u64>, // length n_nonempty + 1; state index range of each dense bucket
    hi_bits: Vec<u64>,
    sel0: Vec<u64>,      // sel0[q] = bit position of (64*q)-th zero in hi_bits
    lo_bits: Vec<u64>,
}

#[inline(always)]
fn select_bit_in_word(word: u64, k: u32) -> u32 {
    #[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
    unsafe {
        let bit = std::arch::x86_64::_pdep_u64(1u64 << k, word);
        return bit.trailing_zeros();
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
    {
        let (mut w, mut rem) = (word, k);
        while rem > 0 {
            w &= w - 1;
            rem -= 1;
        }
        w.trailing_zeros()
    }
}

impl EfIndex {
    #[inline(always)]
    fn select0(&self, z: u64) -> u64 {
        let mut pos = unsafe { *self.sel0.get_unchecked((z >> 6) as usize) };
        let rem0 = (z & 63) as u32;
        if rem0 == 0 {
            return pos;
        }
        let mut rem = rem0 - 1; // 0-indexed among zeros strictly after `pos`!
        pos += 1;
        let mut wi = (pos >> 6) as usize;
        let sh = (pos & 63) as u32;
        let mut w0 = (!unsafe { *self.hi_bits.get_unchecked(wi) }) & (!0u64 << sh);
        loop {
            let c = w0.count_ones();
            if rem < c {
                return (wi as u64) * 64 + select_bit_in_word(w0, rem) as u64;
            }
            rem -= c;
            wi += 1;
            w0 = !unsafe { *self.hi_bits.get_unchecked(wi) };
        }
    }

    #[inline(always)]
    fn get_lo(&self, idx: u64) -> u64 {
        let l = self.ef_l;
        if l == 0 { return 0; }
        let mask = (1u64 << l) - 1;
        let bp = idx * l as u64;
        let wi = (bp >> 6) as usize;
        let sh = (bp & 63) as u32;
        let v = unsafe { *self.lo_bits.get_unchecked(wi) } >> sh;
        let v = if sh + l > 64 {
            v | (unsafe { *self.lo_bits.get_unchecked(wi + 1) } << (64 - sh))
        } else {
            v
        };
        v & mask
    }

    /// O(1) lookup of `(bk, arm_rank)` returning `Some(state_index)` or `None`.
    #[inline(always)]
    fn lookup(&self, bk: u32, arm_rank: u32) -> Option<u64> {
        let dbk = unsafe { *self.bk_map.get_unchecked(bk as usize) };
        if dbk == u32::MAX {
            return None;
        }
        let code = (dbk as u64) * (self.m_arms as u64) + (arm_rank as u64);
        let hi = code >> self.ef_l;
        let lo = code & ((1u64 << self.ef_l) - 1);

        // Start of hi-th bucket in hi_bits:
        let start_bp = if hi == 0 { 0 } else { self.select0(hi - 1) + 1 };
        let start_idx = start_bp - hi;
        // Scan 1-bits starting at start_bp until we hit a 0-bit!
        let mut idx = start_idx;
        let mut wi = (start_bp >> 6) as usize;
        let mut word = unsafe { *self.hi_bits.get_unchecked(wi) } >> (start_bp & 63);
        let mut rem_bits = 64 - (start_bp & 63) as u32;
        loop {
            let ones = word.trailing_ones().min(rem_bits);
            for _ in 0..ones {
                let got = self.get_lo(idx);
                if got == lo {
                    return Some(idx);
                }
                if got > lo {
                    return None;
                }
                idx += 1;
            }
            if ones < rem_bits {
                return None; // hit 0-bit: end of this hi bucket!
            }
            wi += 1;
            word = unsafe { *self.hi_bits.get_unchecked(wi) };
            rem_bits = 64;
        }
    }

    /// Iterate all `(state_idx, arm_rank)` in dense bucket `dbk` sequentially (super fast!).
    #[inline(always)]
    fn iter_dense_bucket<F: FnMut(u64, u32)>(&self, dbk: u32, mut f: F) {
        let lo_idx = unsafe { *self.dense_off.get_unchecked(dbk as usize) };
        let hi_idx = unsafe { *self.dense_off.get_unchecked(dbk as usize + 1) };
        if lo_idx == hi_idx { return; }
        let base_code = (dbk as u64) * (self.m_arms as u64);
        let min_hi = base_code >> self.ef_l;
        let start_bp = if min_hi == 0 { 0 } else { self.select0(min_hi - 1) + 1 };
        let first_idx_in_min_hi = start_bp - min_hi;
        debug_assert!(lo_idx >= first_idx_in_min_hi);
        let mut cur_hi = min_hi;
        let mut cur_idx = first_idx_in_min_hi;
        let mut wi = (start_bp >> 6) as usize;
        let sh = (start_bp & 63) as u32;
        let mut word = unsafe { *self.hi_bits.get_unchecked(wi) } >> sh;
        let mut rem = 64 - sh;

        while cur_idx < hi_idx {
            if word == 0 {
                // All `rem` bits are zeros!
                cur_hi += rem as u64;
                wi += 1;
                word = unsafe { *self.hi_bits.get_unchecked(wi) };
                rem = 64;
                continue;
            }
            let z = word.trailing_zeros();
            if z > 0 {
                let take = z.min(rem);
                cur_hi += take as u64;
                if take == rem {
                    wi += 1;
                    word = unsafe { *self.hi_bits.get_unchecked(wi) };
                    rem = 64;
                } else {
                    word >>= take;
                    rem -= take;
                }
                continue;
            }
            // Lowest bit is 1!
            let ones = word.trailing_ones().min(rem);
            for _ in 0..ones {
                if cur_idx >= lo_idx && cur_idx < hi_idx {
                    let code = (cur_hi << self.ef_l) | self.get_lo(cur_idx);
                    let arm_rank = (code - base_code) as u32;
                    f(cur_idx, arm_rank);
                }
                cur_idx += 1;
                if cur_idx == hi_idx { break; }
            }
            if cur_idx < hi_idx {
                if ones == rem {
                    wi += 1;
                    word = unsafe { *self.hi_bits.get_unchecked(wi) };
                    rem = 64;
                } else {
                    word >>= ones;
                    rem -= ones;
                }
            }
        }
    }

    fn save(&self, path: &str) {
        write_atomic(path, |f| {
            let hdr = [
                INDEX_MAGIC,
                self.w as u64,
                self.n,
                self.m_arms as u64,
                self.n_nonempty as u64,
                self.ef_l as u64,
                self.hi_bits.len() as u64,
                self.sel0.len() as u64,
                self.lo_bits.len() as u64,
            ];
            for x in hdr { f.write_all(&x.to_le_bytes()).unwrap(); }
            for &x in &self.bk_map { f.write_all(&x.to_le_bytes()).unwrap(); }
            for &x in &self.dense_bk { f.write_all(&x.to_le_bytes()).unwrap(); }
            for &x in &self.dense_off { f.write_all(&x.to_le_bytes()).unwrap(); }
            for &x in &self.hi_bits { f.write_all(&x.to_le_bytes()).unwrap(); }
            for &x in &self.sel0 { f.write_all(&x.to_le_bytes()).unwrap(); }
            for &x in &self.lo_bits { f.write_all(&x.to_le_bytes()).unwrap(); }
        });
    }

    fn load(path: &str, expected_w: u32) -> Self {
        let mut f = BufReader::with_capacity(1 << 22, File::open(path).unwrap());
        let mut rd_u64 = || {
            let mut b = [0u8; 8];
            f.read_exact(&mut b).unwrap();
            u64::from_le_bytes(b)
        };
        assert_eq!(rd_u64(), INDEX_MAGIC, "bad index magic");
        let w = rd_u64() as u32;
        assert_eq!(w, expected_w, "index w mismatch");
        let n = rd_u64();
        let m_arms = rd_u64() as u32;
        let n_nonempty = rd_u64() as u32;
        let ef_l = rd_u64() as u32;
        let hi_len = rd_u64() as usize;
        let sel_len = rd_u64() as usize;
        let lo_len = rd_u64() as usize;

        let rd_u32_vec = |f: &mut BufReader<File>, len: usize| -> Vec<u32> {
            let mut v = vec![0u32; len];
            let bytes = unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, len * 4) };
            f.read_exact(bytes).unwrap();
            v
        };
        let rd_u64_vec = |f: &mut BufReader<File>, len: usize| -> Vec<u64> {
            let mut v = vec![0u64; len];
            let bytes = unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, len * 8) };
            f.read_exact(bytes).unwrap();
            v
        };

        let bk_map = rd_u32_vec(&mut f, 1usize << (2 * w));
        let dense_bk = rd_u32_vec(&mut f, n_nonempty as usize);
        let dense_off = rd_u64_vec(&mut f, n_nonempty as usize + 1);
        let hi_bits = rd_u64_vec(&mut f, hi_len);
        let sel0 = rd_u64_vec(&mut f, sel_len);
        let lo_bits = rd_u64_vec(&mut f, lo_len);
        EfIndex { w, n, m_arms, n_nonempty, ef_l, bk_map, dense_bk, dense_off, hi_bits, sel0, lo_bits }
    }
}

// ============================================================================
// External Partitioned BFS -> Sorted State Files -> Elias-Fano Builder
// ============================================================================

#[inline(always)]
fn pack_key(bk: u32, ar: u32) -> u64 {
    ((bk as u64) << 24) | (ar as u64)
}

#[inline(always)]
fn unpack_key(k: u64) -> (u32, u32) {
    ((k >> 24) as u32, (k & 0xFF_FFFF) as u32)
}

fn read_u64_file(path: &Path) -> Vec<u64> {
    if !path.exists() { return Vec::new(); }
    let meta = fs::metadata(path).unwrap();
    let len = (meta.len() / 8) as usize;
    let mut v = vec![0u64; len];
    let mut f = File::open(path).unwrap();
    let bytes = unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, len * 8) };
    f.read_exact(bytes).unwrap();
    v
}

fn write_u64_file(path: &Path, data: &[u64]) {
    let mut f = BufWriter::with_capacity(1 << 20, File::create(path).unwrap());
    let bytes = unsafe { std::slice::from_raw_parts(data.as_ptr() as *const u8, data.len() * 8) };
    f.write_all(bytes).unwrap();
    f.flush().unwrap();
}

fn file_bsearch_u64(f: &File, len: u64, key: u64) -> bool {
    let (mut lo, mut hi) = (0u64, len);
    let mut buf = [0u8; 8];
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        f.read_exact_at(&mut buf, mid * 8).unwrap();
        let v = u64::from_le_bytes(buf);
        if v == key { return true; }
        if v < key { lo = mid + 1; } else { hi = mid; }
    }
    false
}

/// Build the Elias-Fano index via partitioned level-by-level BFS.
/// Peak RAM is O(total_states / parts) during BFS (e.g. < 3 GB at W=24 with parts=256!).
fn build_ef_index(g: &Geo, work_dir: &Path, parts: usize) -> EfIndex {
    let t0 = Instant::now();
    assert!(parts.is_power_of_two() && parts >= 1);
    let p_bits = parts.trailing_zeros();
    let bk_bits = 2 * g.w;
    assert!(p_bits <= bk_bits);
    let part_shift = bk_bits - p_bits;

    fs::create_dir_all(work_dir).unwrap();
    let seen_path = |p: usize| work_dir.join(format!("seen_{p:04}.u64"));
    let front_path = |p: usize| work_dir.join(format!("front_{p:04}.u64"));
    let cand_path = |p: usize| work_dir.join(format!("cand_{p:04}.u64"));

    for p in 0..parts {
        let _ = fs::remove_file(seen_path(p));
        let _ = fs::remove_file(front_path(p));
        let _ = fs::remove_file(cand_path(p));
    }

    // Level 0: all canonical start states (x, y, 0, 0)
    let mut init_parts: Vec<Vec<u64>> = vec![Vec::new(); parts];
    for x in 0..(1u32 << g.w) {
        for y in 0..(1u32 << g.w) {
            let (bk, ar) = g.pack_canon(x, y, 0, 0);
            let p = (bk >> part_shift) as usize;
            init_parts[p].push(pack_key(bk, ar));
        }
    }
    let mut total_seen = 0u64;
    let mut total_front = 0u64;
    let mut seen_lens = vec![0u64; parts];
    for p in 0..parts {
        init_parts[p].sort_unstable();
        init_parts[p].dedup();
        seen_lens[p] = init_parts[p].len() as u64;
        total_seen += init_parts[p].len() as u64;
        total_front += init_parts[p].len() as u64;
        write_u64_file(&seen_path(p), &init_parts[p]);
        write_u64_file(&front_path(p), &init_parts[p]);
    }
    drop(init_parts);
    eprintln!("  BFS level 0: starts={total_seen} parts={parts} ({:.1}s)", t0.elapsed().as_secs_f64());

    // Small sorted in-memory tail buffer per partition so tiny late BFS levels never rewrite `seen[p]`!
    let mut tails: Vec<Vec<u64>> = vec![Vec::new(); parts];
    let nt = threads();
    let mut level = 0usize;
    while total_front > 0 {
        level += 1;
        // Phase A: Expand frontier partitions in parallel; write to ONE shared Mutex<BufWriter> per partition
        // (at most `parts` open FDs total, never hitting ulimit -n!).
        let cand_writers: Vec<Mutex<Option<BufWriter<File>>>> = (0..parts).map(|_| Mutex::new(None)).collect();
        let next_p = AtomicU64::new(0);
        let init_cap = if parts >= 128 { 1024 } else { 4096 };
        let flush_at = if parts >= 128 { 4096 } else { 16384 };
        thread::scope(|s| {
            for _ in 0..nt {
                let next_p = &next_p;
                let cand_writers = &cand_writers;
                s.spawn(move || {
                    let mut bufs: Vec<Vec<u64>> = (0..parts).map(|_| Vec::with_capacity(init_cap)).collect();
                    let flush_buf = |p: usize, buf: &mut Vec<u64>| {
                        if buf.is_empty() { return; }
                        let mut guard = cand_writers[p].lock().unwrap();
                        let f = guard.get_or_insert_with(|| {
                            BufWriter::with_capacity(1 << 18, File::create(cand_path(p)).unwrap())
                        });
                        let bytes = unsafe {
                            std::slice::from_raw_parts(buf.as_ptr() as *const u8, buf.len() * 8)
                        };
                        f.write_all(bytes).unwrap();
                        buf.clear();
                    };
                    loop {
                        let p = next_p.fetch_add(1, Relaxed) as usize;
                        if p >= parts { break; }
                        let front = read_u64_file(&front_path(p));
                        for &key in &front {
                            let (bk, ar) = unpack_key(key);
                            let x = bk >> g.w;
                            let y = bk & g.mask;
                            let (dv, dh, _) = g.unrank_arm(ar);
                            for mv in 0..2 {
                                g.macro_move(x, y, dv, dh, mv, |_, nbk, nar| {
                                    let np = (nbk >> part_shift) as usize;
                                    let b = &mut bufs[np];
                                    b.push(pack_key(nbk, nar));
                                    if b.len() >= flush_at {
                                        flush_buf(np, b);
                                    }
                                });
                            }
                        }
                    }
                    for p in 0..parts { flush_buf(p, &mut bufs[p]); }
                });
            }
        });
        for cw in cand_writers {
            if let Some(mut f) = cw.into_inner().unwrap() { f.flush().unwrap(); }
        }

        // Phase B: Merge candidates into seen[p] (or into `tails[p]` via fast pread bsearch when small!).
        let merge_threads = nt.min(if g.w >= 12 { 4 } else { 8 });
        let next_mp = AtomicU64::new(0);
        let added = AtomicU64::new(0);
        let tails_m: Vec<Mutex<Vec<u64>>> = tails.into_iter().map(Mutex::new).collect();
        let seen_lens_a: Vec<AtomicU64> = seen_lens.iter().map(|&x| AtomicU64::new(x)).collect();
        thread::scope(|s| {
            for _ in 0..merge_threads {
                let next_mp = &next_mp;
                let added = &added;
                let tails_m = &tails_m;
                let seen_lens_a = &seen_lens_a;
                s.spawn(move || {
                    loop {
                        let p = next_mp.fetch_add(1, Relaxed) as usize;
                        if p >= parts { break; }
                        let cp = cand_path(p);
                        if !cp.exists() {
                            write_u64_file(&front_path(p), &[]);
                            continue;
                        }
                        let mut cand = read_u64_file(&cp);
                        let _ = fs::remove_file(&cp);
                        if cand.is_empty() {
                            write_u64_file(&front_path(p), &[]);
                            continue;
                        }
                        cand.sort_unstable();
                        cand.dedup();

                        let slen = seen_lens_a[p].load(Relaxed);
                        let mut tail = tails_m[p].lock().unwrap();

                        // Fast tail paths: avoid rewriting huge `seen[p]` on late BFS levels!
                        if slen >= 100_000 && tail.len() < 400_000 && cand.len() <= (slen as usize / 16).max(2048) {
                            let mut new_front = Vec::new();
                            if cand.len() <= 2048 {
                                let sf = File::open(seen_path(p)).unwrap();
                                for &k in &cand {
                                    if tail.binary_search(&k).is_err() && !file_bsearch_u64(&sf, slen, k) {
                                        new_front.push(k);
                                    }
                                }
                            } else {
                                // First filter `cand` against `tail` in memory
                                let mut rem = Vec::with_capacity(cand.len());
                                let (mut i, mut j) = (0usize, 0usize);
                                while i < cand.len() && j < tail.len() {
                                    if cand[i] < tail[j] { rem.push(cand[i]); i += 1; }
                                    else if cand[i] == tail[j] { i += 1; j += 1; }
                                    else { j += 1; }
                                }
                                if i < cand.len() { rem.extend_from_slice(&cand[i..]); }
                                // Stream `seen[p]` in 1 MB chunks (read-only, zero disk writes!)
                                let mut sf = File::open(seen_path(p)).unwrap();
                                let mut chunk = vec![0u64; 131072];
                                let mut ci = 0usize;
                                let mut left = slen as usize;
                                while ci < rem.len() && left > 0 {
                                    let take = left.min(chunk.len());
                                    let bytes = unsafe {
                                        std::slice::from_raw_parts_mut(chunk.as_mut_ptr() as *mut u8, take * 8)
                                    };
                                    sf.read_exact(bytes).unwrap();
                                    left -= take;
                                    let mut si = 0usize;
                                    while ci < rem.len() && si < take {
                                        if rem[ci] < chunk[si] { new_front.push(rem[ci]); ci += 1; }
                                        else if rem[ci] == chunk[si] { ci += 1; si += 1; }
                                        else { si += 1; }
                                    }
                                }
                                if ci < rem.len() { new_front.extend_from_slice(&rem[ci..]); }
                            }
                            if new_front.is_empty() {
                                write_u64_file(&front_path(p), &[]);
                            } else {
                                added.fetch_add(new_front.len() as u64, Relaxed);
                                write_u64_file(&front_path(p), &new_front);
                                tail.extend_from_slice(&new_front);
                                tail.sort_unstable();
                            }
                            continue;
                        }

                        // Full merge path (also absorbs any accumulated `tail[p]`)
                        let mut seen = read_u64_file(&seen_path(p));
                        let absorbed_tail = !tail.is_empty();
                        if absorbed_tail {
                            let mut combined = Vec::with_capacity(seen.len() + tail.len());
                            let (mut a, mut b) = (0usize, 0usize);
                            while a < seen.len() && b < tail.len() {
                                if seen[a] < tail[b] { combined.push(seen[a]); a += 1; }
                                else { combined.push(tail[b]); b += 1; }
                            }
                            combined.extend_from_slice(&seen[a..]);
                            combined.extend_from_slice(&tail[b..]);
                            seen = combined;
                            tail.clear();
                        }

                        let mut new_front = Vec::new();
                        let (mut i, mut j) = (0usize, 0usize);
                        while i < cand.len() && j < seen.len() {
                            if cand[i] < seen[j] { new_front.push(cand[i]); i += 1; }
                            else if cand[i] == seen[j] { i += 1; j += 1; }
                            else { j += 1; }
                        }
                        if i < cand.len() { new_front.extend_from_slice(&cand[i..]); }
                        drop(cand);

                        if new_front.is_empty() {
                            write_u64_file(&front_path(p), &[]);
                            if absorbed_tail {
                                seen_lens_a[p].store(seen.len() as u64, Relaxed);
                                write_u64_file(&seen_path(p), &seen);
                            }
                        } else {
                            added.fetch_add(new_front.len() as u64, Relaxed);
                            write_u64_file(&front_path(p), &new_front);
                            let mut merged = Vec::with_capacity(seen.len() + new_front.len());
                            let (mut a, mut b) = (0usize, 0usize);
                            while a < seen.len() && b < new_front.len() {
                                if seen[a] < new_front[b] { merged.push(seen[a]); a += 1; }
                                else { merged.push(new_front[b]); b += 1; }
                            }
                            merged.extend_from_slice(&seen[a..]);
                            merged.extend_from_slice(&new_front[b..]);
                            drop(seen);
                            drop(new_front);
                            seen_lens_a[p].store(merged.len() as u64, Relaxed);
                            write_u64_file(&seen_path(p), &merged);
                        }
                    }
                });
            }
        });
        tails = tails_m.into_iter().map(|m| m.into_inner().unwrap()).collect();
        for p in 0..parts { seen_lens[p] = seen_lens_a[p].load(Relaxed); }
        total_front = added.load(Relaxed);
        total_seen += total_front;
        eprintln!(
            "  BFS level {level:2}: +{total_front:10} -> total={total_seen:11} rss={:.2} GB ({:.1}s)",
            peak_rss_kb() as f64 / 1048576.0,
            t0.elapsed().as_secs_f64()
        );
    }

    // Flush any remaining `tails[p]` into `seen[p]` once at the end!
    for p in 0..parts {
        let _ = fs::remove_file(front_path(p));
        if !tails[p].is_empty() {
            let seen = read_u64_file(&seen_path(p));
            let tail = &tails[p];
            let mut merged = Vec::with_capacity(seen.len() + tail.len());
            let (mut a, mut b) = (0usize, 0usize);
            while a < seen.len() && b < tail.len() {
                if seen[a] < tail[b] { merged.push(seen[a]); a += 1; }
                else { merged.push(tail[b]); b += 1; }
            }
            merged.extend_from_slice(&seen[a..]);
            merged.extend_from_slice(&tail[b..]);
            write_u64_file(&seen_path(p), &merged);
        }
    }
    drop(tails);

    // Pass 1 over seen_p: count per-bucket sizes to build bk_map, dense_bk, dense_off
    let nbk = 1usize << bk_bits;
    let mut bk_cnt = vec![0u32; nbk];
    for p in 0..parts {
        let seen = read_u64_file(&seen_path(p));
        for &key in &seen {
            let (bk, _) = unpack_key(key);
            bk_cnt[bk as usize] += 1;
        }
    }
    let mut bk_map = vec![u32::MAX; nbk];
    let mut dense_bk = Vec::new();
    let mut dense_off = Vec::new();
    let mut acc = 0u64;
    for bk in 0..nbk {
        let c = bk_cnt[bk];
        if c > 0 {
            bk_map[bk] = dense_bk.len() as u32;
            dense_bk.push(bk as u32);
            dense_off.push(acc);
            acc += c as u64;
        }
    }
    dense_off.push(acc);
    drop(bk_cnt);
    assert_eq!(acc, total_seen);
    let n_nonempty = dense_bk.len() as u32;

    // Choose optimal Elias-Fano low-bit width L = floor(log2(U / N))
    let universe = (n_nonempty as u64) * (g.m_arms as u64);
    let ratio = (universe / total_seen.max(1)).max(1);
    let ef_l = (63 - ratio.leading_zeros()).min(32);
    let max_hi = (universe - 1) >> ef_l;
    let total_zeros = max_hi + 1;
    let total_hi_bits = total_seen + total_zeros + 64; // +64 guard padding
    let mut hi_bits = vec![0u64; total_hi_bits.div_ceil(64) as usize];
    let mut lo_bits = vec![0u64; (total_seen * ef_l as u64 + 64).div_ceil(64) as usize];
    let lo_mask = if ef_l == 0 { 0 } else { (1u64 << ef_l) - 1 };

    // Pass 2 over seen_p: stream directly into Elias-Fano arrays!
    let mut idx = 0u64;
    for p in 0..parts {
        let sp = seen_path(p);
        let seen = read_u64_file(&sp);
        let _ = fs::remove_file(&sp);
        for &key in &seen {
            let (bk, ar) = unpack_key(key);
            let dbk = bk_map[bk as usize] as u64;
            let code = dbk * (g.m_arms as u64) + (ar as u64);
            let hi = code >> ef_l;
            let bp = idx + hi;
            hi_bits[(bp >> 6) as usize] |= 1u64 << (bp & 63);
            if ef_l > 0 {
                let lo = code & lo_mask;
                let lp = idx * ef_l as u64;
                let wi = (lp >> 6) as usize;
                let sh = (lp & 63) as u32;
                lo_bits[wi] |= lo << sh;
                if sh + ef_l > 64 {
                    lo_bits[wi + 1] |= lo >> (64 - sh);
                }
            }
            idx += 1;
        }
    }
    assert_eq!(idx, total_seen);
    let _ = fs::remove_dir(work_dir);

    // Build select0 directory (1 u64 per 64 zeros in hi_bits)
    let mut sel0 = Vec::with_capacity((total_zeros / 64 + 2) as usize);
    let mut z_seen = 0u64;
    for (wi, &word) in hi_bits.iter().enumerate() {
        let mut zword = !word;
        let zc = zword.count_ones() as u64;
        if z_seen / 64 < (z_seen + zc + 63) / 64 {
            while zword != 0 {
                if (z_seen & 63) == 0 {
                    sel0.push((wi as u64) * 64 + zword.trailing_zeros() as u64);
                }
                zword &= zword - 1;
                z_seen += 1;
            }
        } else {
            z_seen += zc;
        }
    }

    let idx_bytes = bk_map.len() * 4 + dense_bk.len() * 4 + dense_off.len() * 8
        + hi_bits.len() * 8 + sel0.len() * 8 + lo_bits.len() * 8;
    eprintln!(
        "  Elias-Fano built: states={total_seen} nonempty_bk={n_nonempty} ef_l={ef_l} index={:.2} GB ({:.2} B/state) ({:.1}s)",
        idx_bytes as f64 / 1073741824.0,
        idx_bytes as f64 / total_seen as f64,
        t0.elapsed().as_secs_f64()
    );

    EfIndex {
        w: g.w,
        n: total_seen,
        m_arms: g.m_arms,
        n_nonempty,
        ef_l,
        bk_map,
        dense_bk,
        dense_off,
        hi_bits,
        sel0,
        lo_bits,
    }
}

// ============================================================================
// Bit-Packed Values (24-bit byte-aligned fast path + general VBITS)
// ============================================================================

struct Vals {
    buf: Box<[AtomicU8]>,
    vbits: u64,
    mask: u64,
}

impl Vals {
    fn new(n: u64, vbits: u32) -> Self {
        assert!((16..=32).contains(&vbits));
        let bytes = ((n * vbits as u64).div_ceil(8) + 8) as usize;
        let raw = vec![0u8; bytes].into_boxed_slice();
        // SAFETY: AtomicU8 has the exact same size, alignment, and bit validity as u8.
        let buf = unsafe { Box::from_raw(Box::into_raw(raw) as *mut [AtomicU8]) };
        let mask = if vbits == 32 { 0xFFFF_FFFF } else { (1u64 << vbits) - 1 };
        Vals { buf, vbits: vbits as u64, mask }
    }

    #[inline(always)]
    fn byte_len(&self) -> usize {
        self.buf.len()
    }

    /// Borrow as `&[u8]` when no concurrent writers are active.
    unsafe fn as_bytes(&self) -> &[u8] {
        std::slice::from_raw_parts(self.buf.as_ptr() as *const u8, self.buf.len())
    }

    fn as_bytes_mut(&mut self) -> &mut [u8] {
        unsafe { std::slice::from_raw_parts_mut(self.buf.as_mut_ptr() as *mut u8, self.buf.len()) }
    }

    #[inline(always)]
    unsafe fn get(&self, i: u64) -> u64 {
        match self.vbits {
            24 => {
                let b = (i * 3) as usize;
                let b0 = self.buf.get_unchecked(b).load(Relaxed) as u64;
                let b1 = self.buf.get_unchecked(b + 1).load(Relaxed) as u64;
                let b2 = self.buf.get_unchecked(b + 2).load(Relaxed) as u64;
                b0 | (b1 << 8) | (b2 << 16)
            }
            32 => {
                let b = (i * 4) as usize;
                let b0 = self.buf.get_unchecked(b).load(Relaxed) as u64;
                let b1 = self.buf.get_unchecked(b + 1).load(Relaxed) as u64;
                let b2 = self.buf.get_unchecked(b + 2).load(Relaxed) as u64;
                let b3 = self.buf.get_unchecked(b + 3).load(Relaxed) as u64;
                b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
            }
            _ => {
                let bp = i * self.vbits;
                let b0 = (bp >> 3) as usize;
                let mut word = 0u64;
                for j in 0..5 {
                    word |= (self.buf.get_unchecked(b0 + j).load(Relaxed) as u64) << (8 * j);
                }
                (word >> (bp & 7)) & self.mask
            }
        }
    }

    #[inline(always)]
    unsafe fn set(&self, i: u64, v: u64) {
        match self.vbits {
            24 => {
                let b = (i * 3) as usize;
                self.buf.get_unchecked(b).store(v as u8, Relaxed);
                self.buf.get_unchecked(b + 1).store((v >> 8) as u8, Relaxed);
                self.buf.get_unchecked(b + 2).store((v >> 16) as u8, Relaxed);
            }
            32 => {
                let b = (i * 4) as usize;
                self.buf.get_unchecked(b).store(v as u8, Relaxed);
                self.buf.get_unchecked(b + 1).store((v >> 8) as u8, Relaxed);
                self.buf.get_unchecked(b + 2).store((v >> 16) as u8, Relaxed);
                self.buf.get_unchecked(b + 3).store((v >> 24) as u8, Relaxed);
            }
            _ => {
                let bp = i * self.vbits;
                let b0 = (bp >> 3) as usize;
                let sh = bp & 7;
                let m64 = self.mask << sh;
                let v64 = (v & self.mask) << sh;
                for j in 0..5 {
                    let mb = (m64 >> (8 * j)) as u8;
                    if mb == 0 { continue; }
                    let vb = (v64 >> (8 * j)) as u8;
                    let a = self.buf.get_unchecked(b0 + j);
                    if mb == 0xFF {
                        a.store(vb, Relaxed);
                    } else {
                        let _ = a.fetch_update(Relaxed, Relaxed, |old| Some((old & !mb) | vb));
                    }
                }
            }
        }
    }
}

/// Potential U(s) = off[sh] + m * u(s) in units of 1/S (where sh = popcount(dh) = popcount(dv)).
#[derive(Clone)]
struct Pot {
    off: Vec<i64>, // length w + 1
    m: i64,
}

// ============================================================================
// Solver: Gauss-Seidel Sweeps, Refine, Repair, Exact Read-Only Certification
// ============================================================================

struct Solver<'a> {
    g: &'a Geo,
    ef: &'a EfIndex,
    vals: &'a Vals,
    s: i64,
}

impl<'a> Solver<'a> {
    /// Evaluate both macro-moves (`DOWN`, `RIGHT`) for choice state `(x, y, dv, dh)`.
    /// Returns `([v0, v1], [wsum0, wsum1], dead)` where for move `mv`, the certificate inequality is:
    ///   (U << sc) + wsum[mv] * (R << w) <= v[mv]
    /// (with `v[mv] = i64::MIN` if any leaf is missing).
    #[inline(always)]
    fn eval_state(&self, pot: &Pot, x: u32, y: u32, dv: u32, dh: u32) -> ([i64; 2], [i64; 2], bool) {
        let g = self.g;
        let mut vs = [i64::MIN; 2];
        let mut ws = [0i64; 2];
        for mv in 0..2 {
            let mut sum_u = [0i64; 2];
            let mut ok = true;
            let (l0, l1, rew) = g.macro_move(x, y, dv, dh, mv, |br, nbk, nar| {
                if !ok { return; }
                match self.ef.lookup(nbk, nar) {
                    Some(slot) => {
                        // Compute popcount k of nar? Faster: look up from base table!
                        let mut k = 0usize;
                        while k + 1 <= g.w as usize && g.base[k + 1] <= nar { k += 1; }
                        let u_raw = unsafe { self.vals.get(slot) } as i64;
                        sum_u[br] += unsafe { *pot.off.get_unchecked(k) } + pot.m * u_raw;
                    }
                    None => { ok = false; }
                }
            });
            if ok {
                let v = ((rew as i64 * self.s) << g.sc)
                    + (sum_u[0] << (g.w - l0))
                    + (sum_u[1] << (g.w - l1));
                vs[mv] = v;
                ws[mv] = (2 + l0 + l1) as i64;
            }
        }
        let dead = vs[0] == i64::MIN && vs[1] == i64::MIN;
        (vs, ws, dead)
    }

    /// Estimate mean rate `g_half = round(2^w * r_est)` on a sample of dense buckets (before sweep).
    fn sample_gain(&self, pot: &Pot) -> i64 {
        let nb = self.ef.n_nonempty as usize;
        let step = (nb / 256).max(1);
        let sc = self.g.sc;
        let mut sum = 0.0f64;
        let mut cnt = 0u64;
        for dbk in (0..nb).step_by(step) {
            let bk = self.ef.dense_bk[dbk];
            let x = bk >> self.g.w;
            let y = bk & self.g.mask;
            self.ef.iter_dense_bucket(dbk as u32, |slot, ar| {
                let (dv, dh, k) = self.g.unrank_arm(ar);
                let uu = pot.off[k] + pot.m * unsafe { self.vals.get(slot) } as i64;
                let (vs, ws, dead) = self.eval_state(pot, x, y, dv, dh);
                if !dead {
                    let r0 = if vs[0] == i64::MIN { f64::NEG_INFINITY } else { (vs[0] - (uu << sc)) as f64 / ws[0] as f64 };
                    let r1 = if vs[1] == i64::MIN { f64::NEG_INFINITY } else { (vs[1] - (uu << sc)) as f64 / ws[1] as f64 };
                    sum += r0.max(r1);
                    cnt += 1;
                }
            });
        }
        (sum / cnt.max(1) as f64).round() as i64
    }

    /// One in-place Gauss-Seidel sweep using fixed `g_half` (= 2^w * r_est).
    fn sweep(&self, pot: &Pot, g_half: i64, reverse: bool) -> (i64, i64, u64, u64, f64, f64) {
        let nb = self.ef.n_nonempty as usize;
        let sc = self.g.sc;
        let inv = 1.0 / ((pot.m as f64) * ((1u64 << sc) as f64));
        let umax = self.vals.mask as f64;
        par_chunks(nb, 64, |lo, hi| {
            let mut a = (i64::MAX, i64::MIN, u64::MAX, 0u64, f64::INFINITY, f64::NEG_INFINITY);
            for d0 in lo..hi {
                let dbk = if reverse { nb - 1 - d0 } else { d0 };
                let bk = self.ef.dense_bk[dbk];
                let x = bk >> self.g.w;
                let y = bk & self.g.mask;
                self.ef.iter_dense_bucket(dbk as u32, |slot, ar| {
                    let (dv, dh, k) = self.g.unrank_arm(ar);
                    let u_old = unsafe { self.vals.get(slot) };
                    let off = pot.off[k];
                    let uu = off + pot.m * u_old as i64;
                    let (vs, ws, _) = self.eval_state(pot, x, y, dv, dh);
                    let b0 = if vs[0] == i64::MIN { i64::MIN } else { vs[0] - ws[0] * g_half };
                    let b1 = if vs[1] == i64::MIN { i64::MIN } else { vs[1] - ws[1] * g_half };
                    let best = b0.max(b1);
                    let new_u = (((best - (off << sc)) as f64 * inv).round_ties_even()).clamp(0.0, umax) as u64;
                    unsafe { self.vals.set(slot, new_u); }
                    let du = new_u as i64 - u_old as i64;
                    let r0 = if vs[0] == i64::MIN { f64::NEG_INFINITY } else { (vs[0] - (uu << sc)) as f64 / ws[0] as f64 };
                    let r1 = if vs[1] == i64::MIN { f64::NEG_INFINITY } else { (vs[1] - (uu << sc)) as f64 / ws[1] as f64 };
                    let r = r0.max(r1);
                    a = (a.0.min(du), a.1.max(du), a.2.min(new_u), a.3.max(new_u), a.4.min(r), a.5.max(r));
                });
            }
            a
        })
        .into_iter()
        .fold((i64::MAX, i64::MIN, u64::MAX, 0, f64::INFINITY, f64::NEG_INFINITY), |a, x| {
            (a.0.min(x.0), a.1.max(x.1), a.2.min(x.2), a.3.max(x.3), a.4.min(x.4), a.5.max(x.5))
        })
    }

    /// Fit per-popcount offsets `off[0..=w]` and finest step `m` that fits in `VBITS`.
    fn refine(&self, pot: &Pot) -> (Pot, u64) {
        let nb = self.ef.n_nonempty as usize;
        let wp1 = (self.g.w + 1) as usize;
        let parts = par_chunks(nb, 256, |lo, hi| {
            let mut mm = vec![(i64::MAX, i64::MIN); wp1];
            for dbk in lo..hi {
                self.ef.iter_dense_bucket(dbk as u32, |slot, ar| {
                    let mut k = 0usize;
                    while k + 1 < wp1 && self.g.base[k + 1] <= ar { k += 1; }
                    let uu = pot.off[k] + pot.m * unsafe { self.vals.get(slot) } as i64;
                    mm[k] = (mm[k].0.min(uu), mm[k].1.max(uu));
                });
            }
            mm
        });
        let mut mm = vec![(i64::MAX, i64::MIN); wp1];
        for p in parts {
            for k in 0..wp1 {
                mm[k] = (mm[k].0.min(p[k].0), mm[k].1.max(p[k].1));
            }
        }
        let mut mid = vec![0i64; wp1];
        let mut max_half = 0i64;
        for k in 0..wp1 {
            if mm[k].0 <= mm[k].1 {
                mid[k] = (mm[k].0 + mm[k].1).div_euclid(2);
                max_half = max_half.max(mm[k].1 - mid[k]).max(mid[k] - mm[k].0);
            }
        }
        let span = 2 * max_half;
        let margin = span / 8 + 8 * pot.m;
        let m = ((span + 2 * margin) as u64).div_ceil(self.vals.mask).max(1) as i64;
        let mut off = vec![0i64; wp1];
        for k in 0..wp1 {
            off[k] = mid[k] - max_half - margin;
        }
        let new_pot = Pot { off, m };
        par_chunks(nb, 256, |lo, hi| {
            for dbk in lo..hi {
                self.ef.iter_dense_bucket(dbk as u32, |slot, ar| {
                    let mut k = 0usize;
                    while k + 1 < wp1 && self.g.base[k + 1] <= ar { k += 1; }
                    let uu = pot.off[k] + pot.m * unsafe { self.vals.get(slot) } as i64;
                    let nu = ((uu - new_pot.off[k]) as f64 / m as f64).round().clamp(0.0, self.vals.mask as f64) as u64;
                    unsafe { self.vals.set(slot, nu); }
                });
            }
        });
        (new_pot, (margin / m) as u64)
    }

    /// Repair sweep: lower `u` so every state passes target `rq_half` (= target_R << w).
    fn repair(&self, pot: &Pot, rq_half: i64, reverse: bool) -> u64 {
        let nb = self.ef.n_nonempty as usize;
        let sc = self.g.sc;
        par_chunks(nb, 64, |lo, hi| {
            let mut changed = 0u64;
            for d0 in lo..hi {
                let dbk = if reverse { nb - 1 - d0 } else { d0 };
                let bk = self.ef.dense_bk[dbk];
                let x = bk >> self.g.w;
                let y = bk & self.g.mask;
                self.ef.iter_dense_bucket(dbk as u32, |slot, ar| {
                    let (dv, dh, k) = self.g.unrank_arm(ar);
                    let u_old = unsafe { self.vals.get(slot) } as i64;
                    let (vs, ws, _) = self.eval_state(pot, x, y, dv, dh);
                    let b0 = if vs[0] == i64::MIN { i64::MIN } else { vs[0] - ws[0] * rq_half };
                    let b1 = if vs[1] == i64::MIN { i64::MIN } else { vs[1] - ws[1] * rq_half };
                    let bound = (b0.max(b1) - (pot.off[k] << sc)).div_euclid(pot.m << sc);
                    if bound < u_old {
                        unsafe { self.vals.set(slot, bound.max(0) as u64); }
                        changed += 1;
                    }
                });
            }
            changed
        })
        .into_iter()
        .sum()
    }

    /// Read-only exact 64-bit integer certification pass!
    /// Returns `(R, umin, dead, nostart)`.
    fn best_r(&self, pot: &Pot) -> (i64, i64, u64, u64) {
        let g = self.g;
        let mut nostart = 0u64;
        for x in 0..(1u32 << g.w) {
            for y in 0..(1u32 << g.w) {
                let (bk, ar) = g.pack_canon(x, y, 0, 0);
                if self.ef.lookup(bk, ar).is_none() {
                    nostart += 1;
                }
            }
        }
        let nb = self.ef.n_nonempty as usize;
        let sc = g.sc;
        let (r, umin, dead) = par_chunks(nb, 64, |lo, hi| {
            let (mut best, mut umin, mut dead) = (i64::MAX, i64::MAX, 0u64);
            for dbk in lo..hi {
                let bk = self.ef.dense_bk[dbk];
                let x = bk >> g.w;
                let y = bk & g.mask;
                self.ef.iter_dense_bucket(dbk as u32, |slot, ar| {
                    let (dv, dh, k) = g.unrank_arm(ar);
                    let uu = pot.off[k] + pot.m * unsafe { self.vals.get(slot) } as i64;
                    let (vs, ws, is_dead) = self.eval_state(pot, x, y, dv, dh);
                    if is_dead {
                        dead += 1;
                        return;
                    }
                    let r0 = if vs[0] == i64::MIN { i64::MIN } else { (vs[0] - (uu << sc)).div_euclid(ws[0] << g.w) };
                    let r1 = if vs[1] == i64::MIN { i64::MIN } else { (vs[1] - (uu << sc)).div_euclid(ws[1] << g.w) };
                    best = best.min(r0.max(r1));
                    umin = umin.min(uu);
                });
            }
            (best, umin, dead)
        })
        .into_iter()
        .fold((i64::MAX, i64::MAX, 0u64), |a, x| (a.0.min(x.0), a.1.min(x.1), a.2 + x.2));
        (r, umin, dead, nostart)
    }
}

fn save_ckpt(path: &str, w: u32, vbits: u32, log_s: u32, n: u64, phase: u64, its: u64, floor: u64, pot: &Pot, g_half: i64, vals: &Vals) {
    write_atomic(path, |f| {
        let hdr = [CKPT_MAGIC, w as u64, vbits as u64, log_s as u64, n, phase, its, floor, pot.m as u64, g_half as u64];
        for x in hdr { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &pot.off { f.write_all(&x.to_le_bytes()).unwrap(); }
        f.write_all(unsafe { vals.as_bytes() }).unwrap();
    });
}

fn save_cert(path: &str, ef: &EfIndex, pot: &Pot, vals: &Vals, log_s: u32, r: i64, umin: i64) {
    write_atomic(path, |f| {
        let hdr = [
            CERT_MAGIC,
            ef.w as u64,
            vals.vbits,
            log_s as u64,
            ef.n,
            r as u64,
            umin as u64,
            pot.m as u64,
            ef.m_arms as u64,
            ef.n_nonempty as u64,
            ef.ef_l as u64,
            ef.hi_bits.len() as u64,
            ef.sel0.len() as u64,
            ef.lo_bits.len() as u64,
            vals.byte_len() as u64,
        ];
        for x in hdr { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &pot.off { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &ef.bk_map { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &ef.dense_bk { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &ef.dense_off { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &ef.hi_bits { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &ef.sel0 { f.write_all(&x.to_le_bytes()).unwrap(); }
        for &x in &ef.lo_bits { f.write_all(&x.to_le_bytes()).unwrap(); }
        f.write_all(unsafe { vals.as_bytes() }).unwrap();
    });
}

fn run_solve(w: u32, log_s: u32, tol: f64) {
    let t0 = Instant::now();
    let vbits: u32 = std::env::var("VBITS").ok().and_then(|s| s.parse().ok()).unwrap_or(24);
    assert!(vbits == 24 || vbits == 32, "VBITS must be 24 or 32 for race-free byte-aligned parallel writes");
    let maxit: u64 = std::env::var("MAXIT").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    let parts: usize = std::env::var("PARTS").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| {
        if w <= 9 { 1 } else if w == 10 { 16 } else if w == 11 { 64 } else { 256 }
    });
    let work_dir_str = std::env::var("WORK_DIR").unwrap_or_else(|_| format!("/tmp/corner_bfs_w{w}"));
    let idx_path = std::env::var("INDEX").ok();
    let ckpt_path = std::env::var("CKPT").ok();
    let cert_path = std::env::var("CERT").ok();
    let count_only = std::env::var("COUNT_ONLY").map(|s| s == "1").unwrap_or(false);

    let g = Geo::new(w);
    let ef = if let Some(ref p) = idx_path {
        if Path::new(p).exists() {
            eprintln!("loading Elias-Fano index from {p}...");
            EfIndex::load(p, w)
        } else {
            let ef = build_ef_index(&g, Path::new(&work_dir_str), parts);
            eprintln!("saving Elias-Fano index to {p}...");
            ef.save(p);
            ef
        }
    } else {
        build_ef_index(&g, Path::new(&work_dir_str), parts)
    };

    let n = ef.n;
    if count_only {
        println!(
            "W={} (w={w}) choice_states={n} nonempty_bk={} ef_l={} rss={:.2} GB ({:.1}s)",
            2 * w, ef.n_nonempty, ef.ef_l, peak_rss_kb() as f64 / 1048576.0, t0.elapsed().as_secs_f64()
        );
        return;
    }

    let s = 1i64 << log_s;
    let mut vals = Vals::new(n, vbits);
    let wp1 = (w + 1) as usize;
    // Initial coarse step: range <= w + 2
    let init_m = ((((w as u64 + 3) << log_s).div_ceil(vals.mask)) as i64).max(1);
    let mut pot = Pot { off: vec![0i64; wp1], m: init_m };
    let init_u = (3 * s / 2 / pot.m) as u64;
    let (mut phase, mut its, mut floor, mut g_half) = (1u64, 0u64, init_u * 2 / 3, 0i64);

    let resumed = ckpt_path.as_ref().and_then(|p| File::open(p).ok()).map(|f| {
        let mut f = BufReader::with_capacity(1 << 22, f);
        let mut rd = || { let mut b = [0u8; 8]; f.read_exact(&mut b).unwrap(); u64::from_le_bytes(b) };
        assert_eq!(rd(), CKPT_MAGIC, "bad ckpt magic");
        assert_eq!(rd(), w as u64, "ckpt w mismatch");
        assert_eq!(rd(), vbits as u64, "ckpt vbits mismatch");
        assert_eq!(rd(), log_s as u64, "ckpt log_s mismatch");
        assert_eq!(rd(), n, "ckpt state count mismatch");
        phase = rd(); its = rd(); floor = rd();
        pot.m = rd() as i64; g_half = rd() as i64;
        for x in pot.off.iter_mut() { *x = rd() as i64; }
        f.read_exact(vals.as_bytes_mut()).unwrap();
    }).is_some();

    let sv = Solver { g: &g, ef: &ef, vals: &vals, s };
    if resumed {
        eprintln!("resumed from ckpt: it={its} phase={phase}");
    } else {
        par_chunks(ef.n_nonempty as usize, 256, |lo, hi| {
            for dbk in lo..hi {
                for slot in ef.dense_off[dbk]..ef.dense_off[dbk + 1] {
                    unsafe { vals.set(slot, init_u); }
                }
            }
        });
    }

    let (mut best_spread, mut stale) = (f64::INFINITY, 0u32);
    let mut here = 0u64;
    let ts = Instant::now();
    let scale_div = ((1u64 << g.w) as f64) * (s as f64);

    while phase <= 2 && here < maxit {
        g_half = sv.sample_gain(&pot);
        let (dmin, dmax, mut umin, mut umax, rmin, rmax) = sv.sweep(&pot, g_half, false);
        if umin < floor / 2 || umin > 2 * floor {
            let shift = floor as i64 - umin as i64;
            par_chunks(ef.n_nonempty as usize, 256, |lo_b, hi_b| {
                for dbk in lo_b..hi_b {
                    for slot in ef.dense_off[dbk]..ef.dense_off[dbk + 1] {
                        let v = unsafe { vals.get(slot) } as i64;
                        unsafe { vals.set(slot, (v + shift).clamp(0, vals.mask as i64) as u64); }
                    }
                }
            });
            umin = floor;
            umax = (umax as i64 + shift).clamp(0, vals.mask as i64) as u64;
        }
        its += 1;
        here += 1;
        let lo = rmin / scale_div;
        let hi = rmax / scale_div;
        let spread = hi - lo;
        if its <= 5 || its % 5 == 0 || n >= 2_000_000_000 || spread < tol {
            eprintln!(
                "  it={its:3} ph={phase} 2r in [{:.9}, {:.9}] span={:.2e} g={:.9} du=[{dmin},{dmax}] u=[{umin},{umax}] rss={:.2}GB ({:.1}s)",
                2.0 * lo, 2.0 * hi, spread,
                2.0 * (g_half as f64) / scale_div,
                peak_rss_kb() as f64 / 1048576.0,
                ts.elapsed().as_secs_f64()
            );
        }
        if spread < 0.98 * best_spread { best_spread = spread; stale = 0; } else { stale += 1; }
        let switch = spread < tol || stale >= 5 || (phase == 1 && spread < 2e-4) || (dmin >= -1 && dmax <= 1);
        if switch {
            assert!(umin > 0 && umax < vals.mask, "value range exhausted: u=[{umin},{umax}]");
            if phase == 1 {
                let old_m = pot.m;
                (pot, floor) = sv.refine(&pot);
                eprintln!("  refine: step {old_m} -> {} (units of 1/S) ({:.1}s)", pot.m, ts.elapsed().as_secs_f64());
            }
            phase += 1;
            best_spread = f64::INFINITY;
            stale = 0;
            if let Some(ref p) = ckpt_path {
                save_ckpt(p, w, vbits, log_s, n, phase, its, floor, &pot, g_half, &vals);
                eprintln!("  checkpoint saved to {p}");
            }
        }
    }

    if let (Some(ref p), true) = (&ckpt_path, phase <= 2) {
        save_ckpt(p, w, vbits, log_s, n, phase, its, floor, &pot, g_half, &vals);
        println!("W={} choice_states={n} it={its}: MAXIT reached, checkpoint saved to {p}", 2 * w);
        return;
    }

    // Phase 3: repair against a tight target just below g_half!
    g_half = sv.sample_gain(&pot);
    'ladder: for step in [2i64, 4, 8, 16, 32] {
        let target_half = g_half - ((step * pot.m) << g.w >> 2);
        let mut prev_ch = u64::MAX;
        for k in 0..40 {
            let ch = sv.repair(&pot, target_half, (k & 1) == 1);
            its += 1;
            if n >= 2_000_000_000 {
                eprintln!("  repair step={step} k={} ch={ch} ({:.1}s)", k + 1, ts.elapsed().as_secs_f64());
            }
            if ch == 0 {
                eprintln!("  repair converged at step={step} after {} sweeps ({:.1}s)", k + 1, ts.elapsed().as_secs_f64());
                break 'ladder;
            }
            if k >= 4 && ch >= prev_ch {
                eprintln!("  repair stalled at step={step} (ch={ch}), widening target");
                break;
            }
            prev_ch = ch;
        }
    }

    // Final exact read-only integer certification pass!
    let (r, umin, dead, nostart) = sv.best_r(&pot);
    assert!(nostart == 0 && dead == 0, "NOT A CERTIFICATE: nostart={nostart} dead={dead}");
    if let Some(ref p) = cert_path {
        save_cert(p, &ef, &pot, &vals, log_s, r, umin);
        eprintln!("certificate saved to {p}");
    }
    println!(
        "CERTIFIED EagerCorner W={} (w={w}) choice_states={n} it={its} EXACT 2R/S = {} (R={r}, S=2^{log_s}) rss={:.2} GB total={:.1}s",
        2 * w,
        rate_str(r, s),
        peak_rss_kb() as f64 / 1048576.0,
        t0.elapsed().as_secs_f64()
    );
}

fn selftest() {
    // 1. Exhaustive bit-parallel row_step vs scalar for w=1..=6
    for w in 2..=6 {
        let g = Geo::new(w);
        for t in 0..(1u32 << w) {
            for d in 0..(1u32 << w) {
                for let_b in 0..2u32 {
                    let (nd, dc) = g.row_step(let_b, t, d);
                    let (mut tp, mut rp, mut snd) = (0u32, 0u32, 0u32);
                    for k in 0..w {
                        let tk = (t >> k) & 1;
                        let dk = (d >> k) & 1;
                        let tc = tp + dk;
                        let rc = rp.max(tc).max(tp + u32::from(let_b == tk));
                        if rc > rp { snd |= 1 << k; }
                        tp = tc; rp = rc;
                    }
                    assert_eq!((nd, dc), (snd, rp - tp));
                }
            }
        }
        // Check arm_rank <-> unrank_arm bijection
        for r in 0..g.m_arms {
            let (dv, dh, k) = g.unrank_arm(r);
            assert_eq!(dv.count_ones() as usize, k);
            assert_eq!(dh.count_ones() as usize, k);
            assert_eq!(g.arm_rank(dv, dh), r);
        }
    }
    // 2. End-to-end exact check at w=5 (W=10) and w=6 (W=12) with multiple partitions!
    let tmp = Path::new("/tmp/corner_mem_selftest");
    for &(w, parts, exp_n, exp_r) in &[(5u32, 4usize, 5450u64, 420786156i64), (6u32, 8usize, 41590u64, 423277545i64)] {
        let g = Geo::new(w);
        let ef = build_ef_index(&g, &tmp.join(format!("w{w}")), parts);
        assert_eq!(ef.n, exp_n, "state count mismatch at w={w}");
        // Verify every single state via iter_dense_bucket <-> lookup round-trip!
        let mut cnt = 0u64;
        for dbk in 0..ef.n_nonempty {
            let bk = ef.dense_bk[dbk as usize];
            ef.iter_dense_bucket(dbk, |slot, ar| {
                assert_eq!(ef.lookup(bk, ar), Some(slot));
                cnt += 1;
            });
        }
        assert_eq!(cnt, ef.n);
        // Solve and check R within a few units of 2^30!
        let s = 1i64 << 30;
        let vals = Vals::new(ef.n, 24);
        let mut pot = Pot { off: vec![0; (w + 1) as usize], m: ((((w as u64 + 3) << 30).div_ceil(vals.mask)) as i64).max(1) };
        let init_u = (3 * s / 2 / pot.m) as u64;
        for i in 0..ef.n { unsafe { vals.set(i, init_u); } }
        let sv = Solver { g: &g, ef: &ef, vals: &vals, s };
        let mut floor = init_u * 2 / 3;
        for ph in 1..=2 {
            for _ in 0..100 {
                let gh = sv.sample_gain(&pot);
                let (dmin, dmax, umin, _, rmin, rmax) = sv.sweep(&pot, gh, false);
                if umin < floor / 2 || umin > 2 * floor {
                    let sh = floor as i64 - umin as i64;
                    for i in 0..ef.n {
                        let v = unsafe { vals.get(i) } as i64;
                        unsafe { vals.set(i, (v + sh).clamp(0, vals.mask as i64) as u64); }
                    }
                }
                let spread = (rmax - rmin) / (((1u64 << w) as f64) * (s as f64));
                if spread < 1e-9 || (ph == 1 && spread < 2e-4) || (dmin >= -1 && dmax <= 1) { break; }
            }
            if ph == 1 { (pot, floor) = sv.refine(&pot); }
        }
        let gh = sv.sample_gain(&pot);
        for step in [2i64, 4, 8, 16] {
            let th = gh - ((step * pot.m) << w >> 2);
            let mut ok = false;
            for k in 0..40 { if sv.repair(&pot, th, (k & 1) == 1) == 0 { ok = true; break; } }
            if ok { break; }
        }
        let (r, _, dead, nostart) = sv.best_r(&pot);
        assert_eq!(dead, 0);
        assert_eq!(nostart, 0);
        assert!((r - exp_r).abs() <= 500, "w={w}: got R={r}, expected ~{exp_r}");
        eprintln!("SELFTEST PASS w={w} (W={}): states={n} R={r} (ref {exp_r}, diff={})", 2 * w, r - exp_r, n = ef.n);
    }
    let _ = fs::remove_dir_all(tmp);
}

fn main() {
    if std::env::var("SELFTEST").map(|s| s == "1").unwrap_or(false) {
        selftest();
        return;
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: corner-mem W_HALF [LOG2_S=30] [TOL=1e-8]");
        std::process::exit(1);
    }
    let w: u32 = args[1].parse().expect("W_HALF");
    let log_s: u32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(30);
    let tol: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1e-8);
    run_solve(w, log_s, tol);
}
