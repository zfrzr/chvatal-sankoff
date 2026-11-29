// Export a verified `.ecert` certificate (from `corner-mem`) into `(PREFIX.states.u64, PREFIX.W.u64)`
// in the exact `canon3` representation expected by `Stats/Sequences/CornerAutomaton/EagerFast.lean`.
//
// Build: g++ -O3 -fopenmp -std=c++17 -o export_ecert export_ecert.cpp
// Usage: ./export_ecert CERT_FILE OUT_PREFIX
#include <bits/stdc++.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <omp.h>
using namespace std;

static constexpr uint64_t CERT_MAGIC = 0x434f524e43525431ULL; // "CORNCRT1"

struct IndepGeo {
    uint32_t w, mask, m_arms;
    vector<uint16_t> rk;
    vector<uint8_t> pop;
    vector<uint32_t> base, ck;
    vector<vector<uint16_t>> unrk;

    IndepGeo(uint32_t w_) : w(w_), mask((1u << w_) - 1u), rk(1u << w_), pop(1u << w_), unrk(w_ + 1) {
        for (uint32_t d = 0; d < (1u << w); d++) {
            int k = __builtin_popcount(d);
            pop[d] = (uint8_t)k;
            rk[d] = (uint16_t)unrk[k].size();
            unrk[k].push_back((uint16_t)d);
        }
        uint32_t acc = 0;
        for (uint32_t k = 0; k <= w; k++) {
            uint32_t c = (uint32_t)unrk[k].size();
            base.push_back(acc);
            ck.push_back(c);
            acc += c * c;
        }
        m_arms = acc;
    }

    inline uint32_t arm_rank(uint32_t dv, uint32_t dh) const {
        uint32_t k = pop[dv];
        return base[k] + (uint32_t)rk[dv] * ck[k] + (uint32_t)rk[dh];
    }

    inline tuple<uint32_t, uint32_t, uint32_t> unrank(uint32_t ar) const {
        uint32_t k = 0;
        while (k + 1 <= w && base[k + 1] <= ar) k++;
        uint32_t rem = ar - base[k];
        uint32_t rv = rem / ck[k], rh = rem % ck[k];
        return {unrk[k][rv], unrk[k][rh], k};
    }

    inline pair<uint32_t, uint32_t> row_step_scalar(uint32_t letter, uint32_t t, uint32_t d) const {
        int Tp = 0, Rp = 0;
        uint32_t nd = 0;
        for (uint32_t i = 0; i < w; i++) {
            int tk = (int)((t >> i) & 1u);
            int dk = (int)((d >> i) & 1u);
            int Tc = Tp + dk;
            int Rc = Rp;
            if (Tc > Rc) Rc = Tc;
            int diag = Tp + ((int)letter == tk ? 1 : 0);
            if (diag > Rc) Rc = diag;
            if (Rc > Rp) nd |= (1u << i);
            Tp = Tc;
            Rp = Rc;
        }
        return {nd, (uint32_t)(Rp - Tp)};
    }

    inline uint32_t zero_lead1s(uint32_t t, uint32_t d) const {
        for (uint32_t i = 0; i < w; i++) {
            if ((d >> i) & 1u) t &= ~(1u << i);
            else break;
        }
        return t;
    }

    // `corner-mem` canonicalization (for looking up inside `.ecert`)
    inline pair<uint32_t, uint32_t> canon(uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        auto pack = [&](uint32_t a, uint32_t b, uint32_t c, uint32_t d) -> uint64_t {
            a = zero_lead1s(a, c);
            b = zero_lead1s(b, d);
            return ((uint64_t)a << (3 * w)) | ((uint64_t)b << (2 * w)) | ((uint64_t)c << w) | d;
        };
        uint64_t best = pack(x, y, dv, dh);
        best = min(best, pack(x ^ mask, y ^ mask, dv, dh));
        best = min(best, pack(y, x, dh, dv));
        best = min(best, pack(y ^ mask, x ^ mask, dh, dv));
        uint32_t cx = (uint32_t)((best >> (3 * w)) & mask);
        uint32_t cy = (uint32_t)((best >> (2 * w)) & mask);
        uint32_t cdv = (uint32_t)((best >> w) & mask);
        uint32_t cdh = (uint32_t)(best & mask);
        return {(cx << w) | cy, arm_rank(cdv, cdh)};
    }

    // Exact `Fast.lean` `canon3` canonicalization: returns (cdv, cdh, cx, cy)
    inline tuple<uint32_t, uint32_t, uint32_t, uint32_t> canon3_lean(
            uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        uint32_t P = 1u << w;
        auto bestXY = [&](uint32_t a, uint32_t b, uint32_t da, uint32_t db) -> uint64_t {
            uint64_t v0 = (uint64_t)zero_lead1s(a, da) * P + zero_lead1s(b, db);
            uint64_t v1 = (uint64_t)zero_lead1s(mask - a, da) * P + zero_lead1s(mask - b, db);
            return min(v0, v1);
        };
        uint32_t cdv, cdh;
        uint64_t cxy;
        if (dv < dh) {
            cdv = dv; cdh = dh; cxy = bestXY(x, y, dv, dh);
        } else if (dh < dv) {
            cdv = dh; cdh = dv; cxy = bestXY(y, x, dh, dv);
        } else {
            cdv = dv; cdh = dh;
            cxy = min(bestXY(x, y, dv, dh), bestXY(y, x, dh, dv));
        }
        return {cdv, cdh, (uint32_t)(cxy / P), (uint32_t)(cxy % P)};
    }
};

struct MmapCert {
    const uint8_t *base_ptr = nullptr;
    size_t fsize = 0;

    uint32_t w = 0, vbits = 0, log_s = 0, m_arms = 0, n_nonempty = 0, ef_l = 0;
    uint64_t n = 0, hi_len = 0, sel_len = 0, lo_len = 0, vals_len = 0;
    int64_t R_hdr = 0, umin_hdr = 0, pot_m = 0;

    const uint8_t *pot_off_bytes = nullptr;
    const uint8_t *bk_map_bytes = nullptr;
    const uint8_t *dense_bk_bytes = nullptr;
    const uint8_t *dense_off_bytes = nullptr;
    const uint8_t *hi_bits_bytes = nullptr;
    const uint8_t *sel0_bytes = nullptr;
    const uint8_t *lo_bits_bytes = nullptr;
    const uint8_t *vals = nullptr;

    static inline uint64_t read_u64_raw(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
    static inline int64_t read_i64_raw(const uint8_t *p) { int64_t v; memcpy(&v, p, 8); return v; }
    static inline uint32_t read_u32_raw(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

    inline int64_t pot_off_at(size_t k) const { return read_i64_raw(pot_off_bytes + k * 8); }
    inline uint32_t bk_map_at(size_t bk) const { return read_u32_raw(bk_map_bytes + bk * 4); }
    inline uint32_t dense_bk_at(size_t dbk) const { return read_u32_raw(dense_bk_bytes + dbk * 4); }
    inline uint64_t dense_off_at(size_t dbk) const { return read_u64_raw(dense_off_bytes + dbk * 8); }
    inline uint64_t hi_word_at(size_t wi) const { return read_u64_raw(hi_bits_bytes + wi * 8); }
    inline uint64_t sel0_at(size_t q) const { return read_u64_raw(sel0_bytes + q * 8); }
    inline uint64_t lo_word_at(size_t wi) const { return read_u64_raw(lo_bits_bytes + wi * 8); }

    void open(const char *path) {
        int fd = ::open(path, O_RDONLY);
        if (fd < 0) { perror("open"); exit(1); }
        struct stat st;
        if (fstat(fd, &st) < 0) { perror("fstat"); exit(1); }
        if (!S_ISREG(st.st_mode) || st.st_size < (off_t)(15 * 8)) {
            ::close(fd);
            fprintf(stderr, "FAIL: certificate file too small or not a regular file\n");
            exit(1);
        }
        fsize = (size_t)st.st_size;
        void *p = mmap(nullptr, fsize, PROT_READ, MAP_SHARED, fd, 0);
        ::close(fd);
        if (p == MAP_FAILED) { perror("mmap"); exit(1); }
        base_ptr = (const uint8_t *)p;

        if (read_u64_raw(base_ptr + 0 * 8) != CERT_MAGIC) { fprintf(stderr, "FAIL: bad magic\n"); exit(1); }
        uint64_t w_raw = read_u64_raw(base_ptr + 1 * 8);
        uint64_t vbits_raw = read_u64_raw(base_ptr + 2 * 8);
        uint64_t log_s_raw = read_u64_raw(base_ptr + 3 * 8);
        n = read_u64_raw(base_ptr + 4 * 8);
        R_hdr = read_i64_raw(base_ptr + 5 * 8);
        umin_hdr = read_i64_raw(base_ptr + 6 * 8);
        pot_m = read_i64_raw(base_ptr + 7 * 8);
        uint64_t m_arms_raw = read_u64_raw(base_ptr + 8 * 8);
        uint64_t n_nonempty_raw = read_u64_raw(base_ptr + 9 * 8);
        uint64_t ef_l_raw = read_u64_raw(base_ptr + 10 * 8);
        hi_len = read_u64_raw(base_ptr + 11 * 8);
        sel_len = read_u64_raw(base_ptr + 12 * 8);
        lo_len = read_u64_raw(base_ptr + 13 * 8);
        vals_len = read_u64_raw(base_ptr + 14 * 8);

        if (w_raw < 1 || w_raw > 15 ||
            (vbits_raw != 24 && vbits_raw != 32) ||
            log_s_raw > 60 ||
            n == 0 ||
            R_hdr < 0 ||
            m_arms_raw == 0 || m_arms_raw > UINT32_MAX ||
            n_nonempty_raw == 0 || n_nonempty_raw > (1ULL << (2 * w_raw)) ||
            ef_l_raw > 32 ||
            hi_len == 0) {
            fprintf(stderr, "FAIL: invalid header parameters\n");
            exit(1);
        }
        w = (uint32_t)w_raw;
        vbits = (uint32_t)vbits_raw;
        log_s = (uint32_t)log_s_raw;
        m_arms = (uint32_t)m_arms_raw;
        n_nonempty = (uint32_t)n_nonempty_raw;
        ef_l = (uint32_t)ef_l_raw;

        size_t off = 15 * 8;
        auto take_bytes = [&](uint64_t count, size_t elem_sz) -> const uint8_t * {
            if (count > (uint64_t)((fsize - off) / elem_sz)) {
                fprintf(stderr, "FAIL: section overflows file size\n");
                exit(1);
            }
            const uint8_t *ptr = base_ptr + off;
            off += (size_t)count * elem_sz;
            return ptr;
        };

        pot_off_bytes = take_bytes((uint64_t)w + 1, 8);
        bk_map_bytes = take_bytes(1ULL << (2 * w), 4);
        dense_bk_bytes = take_bytes(n_nonempty, 4);
        dense_off_bytes = take_bytes((uint64_t)n_nonempty + 1, 8);
        hi_bits_bytes = take_bytes(hi_len, 8);
        sel0_bytes = take_bytes(sel_len, 8);
        lo_bits_bytes = take_bytes(lo_len, 8);
        vals = take_bytes(vals_len, 1);
        if (off != fsize) {
            fprintf(stderr, "FAIL: file size mismatch: parsed %zu vs actual %zu\n", off, fsize);
            exit(1);
        }

        uint64_t bytes_per_val = vbits / 8;
        if (n > vals_len / bytes_per_val) {
            fprintf(stderr, "FAIL: vals_len too small for n\n");
            exit(1);
        }
        if (ef_l > 0 && ((unsigned __int128)n * ef_l > (unsigned __int128)lo_len * 64)) {
            fprintf(stderr, "FAIL: lo_len too small for n\n");
            exit(1);
        }
    }

    void validate_index() const {
        const uint64_t nbk = 1ULL << (2 * w);
        const uint64_t universe = (uint64_t)n_nonempty * (uint64_t)m_arms;
        if (n > universe || dense_off_at(0) != 0 || dense_off_at(n_nonempty) != n) {
            fprintf(stderr, "FAIL: bad dense_off or universe bounds\n");
            exit(1);
        }
        uint64_t bad_bk = 0;
        #pragma omp parallel for schedule(static, 4096) reduction(+:bad_bk)
        for (uint32_t dbk = 0; dbk < n_nonempty; dbk++) {
            uint64_t a = dense_off_at(dbk), b = dense_off_at(dbk + 1);
            uint32_t bk = dense_bk_at(dbk);
            if (a >= b || b > n || bk >= nbk) { bad_bk++; continue; }
            if (dbk > 0 && dense_bk_at(dbk - 1) >= bk) { bad_bk++; continue; }
            if (bk_map_at(bk) != dbk) { bad_bk++; continue; }
        }
        #pragma omp parallel for schedule(static, 4096) reduction(+:bad_bk)
        for (uint64_t bk = 0; bk < nbk; bk++) {
            uint32_t dbk = bk_map_at((size_t)bk);
            if (dbk != UINT32_MAX && (dbk >= n_nonempty || dense_bk_at(dbk) != (uint32_t)bk)) bad_bk++;
        }
        if (bad_bk > 0) {
            fprintf(stderr, "FAIL: corrupt bk_map / dense_bk / dense_off directory\n");
            exit(1);
        }

        const size_t BLK = 4096;
        const size_t nblk = (size_t)((hi_len + BLK - 1) / BLK);
        vector<uint64_t> ones_blk(nblk, 0), zeros_blk(nblk, 0);
        #pragma omp parallel for schedule(static)
        for (size_t bi = 0; bi < nblk; bi++) {
            size_t wi0 = bi * BLK, wi1 = min(wi0 + BLK, (size_t)hi_len);
            uint64_t o = 0, z = 0;
            for (size_t wi = wi0; wi < wi1; wi++) {
                uint32_t c1 = (uint32_t)__builtin_popcountll(hi_word_at(wi));
                o += c1; z += 64u - c1;
            }
            ones_blk[bi] = o; zeros_blk[bi] = z;
        }
        vector<uint64_t> z_pref(nblk, 0);
        uint64_t total_ones = 0, total_zeros = 0;
        for (size_t bi = 0; bi < nblk; bi++) {
            z_pref[bi] = total_zeros;
            total_ones += ones_blk[bi];
            total_zeros += zeros_blk[bi];
        }
        uint64_t max_hi = (universe - 1) >> ef_l;
        if (total_ones != n || total_zeros < max_hi + 1 || sel_len != (total_zeros + 63) / 64) {
            fprintf(stderr, "FAIL: bad Elias-Fano hi_bits/sel0 counts\n");
            exit(1);
        }
        uint64_t bad_sel = 0;
        #pragma omp parallel for schedule(static) reduction(+:bad_sel)
        for (size_t bi = 0; bi < nblk; bi++) {
            size_t wi0 = bi * BLK, wi1 = min(wi0 + BLK, (size_t)hi_len);
            uint64_t z_seen = z_pref[bi];
            for (size_t wi = wi0; wi < wi1; wi++) {
                uint64_t zword = ~hi_word_at(wi);
                uint32_t zc = (uint32_t)__builtin_popcountll(zword);
                if (zc > 0 && (z_seen >> 6) < ((z_seen + zc + 63) >> 6)) {
                    while (zword != 0) {
                        if ((z_seen & 63) == 0 && sel0_at((size_t)(z_seen >> 6)) != (uint64_t)wi * 64 + (uint64_t)__builtin_ctzll(zword)) bad_sel++;
                        zword &= zword - 1;
                        z_seen++;
                    }
                } else {
                    z_seen += zc;
                }
            }
        }
        if (bad_sel > 0) {
            fprintf(stderr, "FAIL: sel0 directory disagrees with hi_bits\n");
            exit(1);
        }
    }

    inline uint64_t get_val(uint64_t i) const {
        if (vbits == 24) {
            const uint8_t *p = vals + i * 3;
            return (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16);
        } else if (vbits == 32) {
            uint32_t v; memcpy(&v, vals + i * 4, 4); return (uint64_t)v;
        }
        fprintf(stderr, "unsupported vbits %u\n", vbits); exit(1);
    }

    inline uint64_t select0(uint64_t z) const {
        uint64_t pos = sel0_at((size_t)(z >> 6));
        uint32_t rem0 = (uint32_t)(z & 63);
        if (rem0 == 0) return pos;
        uint32_t rem = rem0 - 1;
        pos += 1;
        size_t wi = (size_t)(pos >> 6);
        uint32_t sh = (uint32_t)(pos & 63);
        uint64_t w0 = (~hi_word_at(wi)) & (~0ULL << sh);
        while (true) {
            uint32_t c = (uint32_t)__builtin_popcountll(w0);
            if (rem < c) {
                while (rem > 0) { w0 &= w0 - 1; rem--; }
                return (uint64_t)wi * 64 + (uint64_t)__builtin_ctzll(w0);
            }
            rem -= c; wi++; w0 = ~hi_word_at(wi);
        }
    }

    inline uint64_t get_lo(uint64_t idx) const {
        if (ef_l == 0) return 0;
        uint64_t mask = (1ULL << ef_l) - 1;
        uint64_t bp = idx * ef_l;
        size_t wi = (size_t)(bp >> 6);
        uint32_t sh = (uint32_t)(bp & 63);
        uint64_t v = lo_word_at(wi) >> sh;
        if (sh + ef_l > 64) v |= lo_word_at(wi + 1) << (64 - sh);
        return v & mask;
    }

    inline int64_t lookup(uint32_t bk, uint32_t ar) const {
        if (bk >= (1u << (2 * w)) || ar >= m_arms) return -1;
        uint32_t dbk = bk_map_at(bk);
        if (dbk == UINT32_MAX) return -1;
        uint64_t code = (uint64_t)dbk * m_arms + ar;
        uint64_t hi = code >> ef_l;
        uint64_t lo = (ef_l == 0) ? 0 : (code & ((1ULL << ef_l) - 1));
        uint64_t start_bp = (hi == 0) ? 0 : (select0(hi - 1) + 1);
        uint64_t idx = start_bp - hi;
        size_t wi = (size_t)(start_bp >> 6);
        uint32_t sh = (uint32_t)(start_bp & 63);
        uint64_t word = hi_word_at(wi) >> sh;
        uint32_t rem = 64 - sh;
        while (true) {
            uint32_t ones = (word == ~0ULL) ? rem : min((uint32_t)__builtin_ctzll(~word), rem);
            for (uint32_t i = 0; i < ones; i++) {
                uint64_t got = get_lo(idx);
                if (got == lo) return (int64_t)idx;
                if (got > lo) return -1;
                idx++;
            }
            if (ones < rem) return -1;
            wi++; word = hi_word_at(wi); rem = 64;
        }
    }
};

template <typename Fn>
static void forced_right_scalar(const IndepGeo &g, uint32_t x, uint32_t y, uint32_t dv, uint32_t dh, uint32_t rem, Fn &&emit) {
    if (rem == 0) {
        auto [bk, ar] = g.canon(x, y, dv, dh);
        emit(bk, ar);
        return;
    }
    uint32_t w1 = g.w - 1;
    for (uint32_t nb = 0; nb < 2; nb++) {
        auto [ndv, dc] = g.row_step_scalar(nb, x, dv);
        uint32_t ndh = (dh >> 1) | (dc << w1);
        uint32_t yn = (y >> 1) | (nb << w1);
        forced_right_scalar(g, x, yn, ndv, ndh, rem - 1, emit);
    }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s CERT_FILE OUT_PREFIX\n", argv[0]);
        return 1;
    }
    MmapCert cert;
    cert.open(argv[1]);
    IndepGeo g(cert.w);
    if (g.m_arms != cert.m_arms) {
        fprintf(stderr, "FAIL: m_arms mismatch (%u vs %u)\n", g.m_arms, cert.m_arms);
        return 1;
    }
    cert.validate_index();
    const __int128 S = (__int128)1 << cert.log_s;
    const __int128 pow_w1 = (__int128)1 << (g.w + 1);
    const __int128 pow_w = (__int128)1 << g.w;
    const uint64_t P = 1ULL << g.w;

    for (uint32_t x = 0; x < (1u << g.w); x++) {
        for (uint32_t y = 0; y < (1u << g.w); y++) {
            auto [bk, ar] = g.canon(x, y, 0, 0);
            if (cert.lookup(bk, ar) < 0) {
                fprintf(stderr, "FAIL: missing start state\n");
                return 1;
            }
        }
    }

    vector<uint64_t> out_states(cert.n);
    vector<int64_t> raw_U(cert.n);
    vector<uint8_t> out_mv(cert.n);

    int64_t min_U = INT64_MAX;
    int64_t min_R = INT64_MAX;
    uint64_t bad_states = 0;
    uint64_t checked_states = 0;

    #pragma omp parallel for schedule(dynamic, 64) reduction(min:min_U, min_R) reduction(+:bad_states, checked_states)
    for (uint32_t dbk = 0; dbk < cert.n_nonempty; dbk++) {
        uint64_t lo_idx = cert.dense_off_at(dbk);
        uint64_t hi_idx = cert.dense_off_at(dbk + 1);
        if (lo_idx == hi_idx) continue;
        uint32_t bk = cert.dense_bk_at(dbk);
        uint32_t x = bk >> g.w;
        uint32_t y = bk & g.mask;
        uint64_t base_code = (uint64_t)dbk * g.m_arms;
        uint64_t min_hi = base_code >> cert.ef_l;
        uint64_t start_bp = (min_hi == 0) ? 0 : (cert.select0(min_hi - 1) + 1);
        uint64_t cur_hi = min_hi;
        uint64_t cur_idx = start_bp - min_hi;
        if (cur_idx > lo_idx) { bad_states++; continue; }
        size_t wi = (size_t)(start_bp >> 6);
        uint32_t sh = (uint32_t)(start_bp & 63);
        uint64_t word = cert.hi_word_at(wi) >> sh;
        uint32_t rem = 64 - sh;
        uint64_t prev_code = 0;
        bool have_prev = false;

        while (cur_idx < hi_idx) {
            if (word == 0) { cur_hi += rem; wi++; word = cert.hi_word_at(wi); rem = 64; continue; }
            uint32_t z = (uint32_t)__builtin_ctzll(word);
            if (z > 0) {
                uint32_t take = min(z, rem);
                cur_hi += take;
                if (take == rem) { wi++; word = cert.hi_word_at(wi); rem = 64; }
                else { word >>= take; rem -= take; }
                continue;
            }
            uint32_t ones = (word == ~0ULL) ? rem : min((uint32_t)__builtin_ctzll(~word), rem);
            for (uint32_t oi = 0; oi < ones && cur_idx < hi_idx; oi++, cur_idx++) {
                if (cur_idx < lo_idx) continue;
                uint64_t code = (cur_hi << cert.ef_l) | cert.get_lo(cur_idx);
                if (code < base_code || code - base_code >= g.m_arms) { bad_states++; continue; }
                if (have_prev && code <= prev_code) { bad_states++; continue; }
                prev_code = code;
                have_prev = true;

                uint32_t ar = (uint32_t)(code - base_code);
                auto [dv, dh, k] = g.unrank(ar);
                auto [cbk, car] = g.canon(x, y, dv, dh);
                if (cbk != bk || car != ar) { bad_states++; continue; }

                __int128 U_s_128 = (__int128)cert.pot_off_at(k) + (__int128)cert.pot_m * (__int128)cert.get_val(cur_idx);
                if (U_s_128 < -((__int128)1 << 61) || U_s_128 > ((__int128)1 << 61)) {
                    bad_states++;
                    continue;
                }
                int64_t U_s = (int64_t)U_s_128;
                if (U_s < min_U) min_U = U_s;

                // Convert to exact Fast.lean canon3 representative (cdv, cdh, cx, cy)
                auto [cdv, cdh, cx, cy] = g.canon3_lean(x, y, dv, dh);
                uint64_t keyA = (uint64_t)cdv + P * ((uint64_t)cdh + P * (uint64_t)cx);
                out_states[cur_idx] = (keyA << g.w) | cy;
                raw_U[cur_idx] = U_s;

                // Evaluate BOTH moves directly on (cx, cy, cdv, cdh) so mv matches Fast.lean
                int64_t best_r = INT64_MIN;
                uint8_t best_mv = 0;
                for (int mv = 0; mv < 2; mv++) {
                    uint32_t mx = cx, my = cy, mdv = cdv, mdh = cdh;
                    if (mv == 1) { swap(mx, my); swap(mdv, mdh); }
                    uint32_t dv0 = mdv & 1u;
                    uint32_t Ls[2];
                    __int128 sumU[2] = {0, 0};
                    bool ok = true;
                    for (uint32_t b = 0; b < 2; b++) {
                        auto [ndh, dc] = g.row_step_scalar(b, my, mdh);
                        uint32_t ndv = (mdv >> 1) | (dc << (g.w - 1));
                        uint32_t xn = (mx >> 1) | (b << (g.w - 1));
                        if (dv0 && ndh == 0) { ok = false; break; }
                        uint32_t L = dv0 ? ((uint32_t)__builtin_ctz(ndh) + 1u) : 0u;
                        if (L > g.w) { ok = false; break; }
                        Ls[b] = L;
                        forced_right_scalar(g, xn, my, ndv, ndh, L, [&](uint32_t nbk, uint32_t nar) {
                            if (!ok) return;
                            int64_t slot = cert.lookup(nbk, nar);
                            if (slot < 0) { ok = false; return; }
                            uint32_t nk = 0;
                            while (nk + 1 <= g.w && g.base[nk + 1] <= nar) nk++;
                            sumU[b] += (__int128)cert.pot_off_at(nk) + (__int128)cert.pot_m * (__int128)cert.get_val((uint64_t)slot);
                        });
                    }
                    if (!ok) continue;
                    __int128 rhs = (__int128)dv0 * S * pow_w1
                                 + sumU[0] * ((__int128)1 << (g.w - Ls[0]))
                                 + sumU[1] * ((__int128)1 << (g.w - Ls[1]));
                    __int128 num = rhs - U_s_128 * pow_w1;
                    __int128 den = (__int128)(2 + Ls[0] + Ls[1]) * pow_w;
                    __int128 rv = (num >= 0) ? (num / den) : ((num - den + 1) / den);
                    int64_t rv64 = (rv < (__int128)(INT64_MIN + 1)) ? (INT64_MIN + 1)
                                 : (rv > (__int128)INT64_MAX)       ? INT64_MAX
                                 : (int64_t)rv;
                    if (rv64 > best_r) { best_r = rv64; best_mv = (uint8_t)(mv + 1); }
                }
                if (best_mv == 0) { fprintf(stderr, "FATAL: dead state at idx %llu\n", (unsigned long long)cur_idx); exit(1); }
                out_mv[cur_idx] = best_mv;
                if (best_r < min_R) min_R = best_r;
                checked_states++;
            }
            if (cur_idx < hi_idx) {
                if (ones == rem) { wi++; word = cert.hi_word_at(wi); rem = 64; }
                else { word >>= ones; rem -= ones; }
            }
        }
    }

    if (bad_states > 0 || checked_states != cert.n || min_R < cert.R_hdr) {
        fprintf(stderr, "FAIL: certificate validation failed (bad=%llu checked=%llu/%llu min_R=%lld hdr_R=%lld)\n",
                (unsigned long long)bad_states, (unsigned long long)checked_states,
                (unsigned long long)cert.n, (long long)min_R, (long long)cert.R_hdr);
        return 1;
    }

    vector<uint64_t> out_W(cert.n);
    uint64_t max_U = 0;
    for (uint64_t i = 0; i < cert.n; i++) {
        __int128 diff = (__int128)raw_U[i] - (__int128)min_U;
        if (diff < 0 || diff >= ((__int128)1 << 62)) {
            fprintf(stderr, "FAIL: shifted potential overflows 62-bit packing\n");
            return 1;
        }
        uint64_t u = (uint64_t)diff;
        if (u > max_U) max_U = u;
        out_W[i] = (u << 2) | (uint64_t)out_mv[i];
    }

    string prefix = argv[2];
    FILE *fs = fopen((prefix + ".states.u64").c_str(), "wb");
    fwrite(out_states.data(), sizeof(uint64_t), cert.n, fs);
    fclose(fs);
    FILE *fw = fopen((prefix + ".W.u64").c_str(), "wb");
    fwrite(out_W.data(), sizeof(uint64_t), cert.n, fw);
    fclose(fw);

    printf("EXPORTED %s: W=%u (w=%u) states=%llu log_s=%u R=%lld K=%llu\n",
           prefix.c_str(), 2 * g.w, g.w, (unsigned long long)cert.n,
           cert.log_s, (long long)min_R, (unsigned long long)max_U);
    return 0;
}
