"""Write an eager-contraction balanced corner certificate as Lean 4 files checked by the kernel.

usage: python3 scripts/corner_automaton/gen_lean_eager.py PREFIX,W_HALF,LOG2_S,R NAME [CHUNK=512 [PACK [CHECKS=64]]]

PREFIX.states.u64 and PREFIX.W.u64 are produced by `export_ecert` from a `.ecert` file.
Writes Stats/Sequences/CornerAutomaton/NAME.lean and NAME/{Data*,Nodes*,Table,Check*,Glue*}.lean.
"""
import argparse
from array import array
import bisect
import sys
from pathlib import Path
try:
    import numpy as np
except ImportError:
    np = None

ROOT = Path(__file__).resolve().parents[2] / "Stats" / "Sequences" / "CornerAutomaton"
SUB = 256
DATA_STATES = 32768
PART = 8000


def rev_bits_vec(arr, n):
    out = np.zeros_like(arr)
    for i in range(n):
        out |= ((arr >> i) & 1) << (n - 1 - i)
    return out


def main():
    ap = argparse.ArgumentParser(description="Emit Lean 4 eager-contraction corner certificate.")
    ap.add_argument("cert", help="PREFIX,W_HALF,LOG2_S,R")
    ap.add_argument("name", help="Target module name under Stats/Sequences/CornerAutomaton/")
    ap.add_argument("chunk", nargs="?", type=int, default=512)
    ap.add_argument("pack", nargs="?", type=int, default=None)
    ap.add_argument("checks", nargs="?", type=int, default=64)
    args = ap.parse_args()

    prefix, w_, logs_, r_ = args.cert.split(",")
    w = int(w_)
    log_s = int(logs_)
    S = 1 << log_s
    R = int(r_)
    name = args.name
    chunk = args.chunk
    pack = args.pack if args.pack is not None else min(w, 8, chunk.bit_length() - 1)
    checks = args.checks

    assert 2 <= pack <= w and (1 << pack) <= chunk
    w3 = 3 * w
    bk = w - pack
    depth_leaf = w3 + bk
    P = 1 << w
    P2 = P * P
    P2w = 1 << (w + 1)
    mask = P - 1
    H = 1 << (w - 1)
    L = 1 << bk

    def rev(x, n):
        return int(format(x, f"0{n}b")[::-1], 2) if n else 0

    if np is not None:
        raw_states = np.fromfile(prefix + ".states.u64", dtype=np.uint64)
        W = np.fromfile(prefix + ".W.u64", dtype=np.uint64)
        assert len(raw_states) == len(W) and len(W) > 0
        keyA = raw_states >> w
        y = raw_states & np.uint64(mask)
        y_lo = y & np.uint64(L - 1)
        y_slot = y >> bk
        trie_keys = (rev_bits_vec(keyA, w3) << w) | (rev_bits_vec(y_lo, bk) << pack) | y_slot
        order = np.argsort(trie_keys)
        states = trie_keys[order]
        W = W[order]
        del raw_states, keyA, y, y_lo, y_slot, trie_keys, order
        K = int(W.max() >> np.uint64(2))
        wb = int(W.max()).bit_length()
        def split(lo, hi, depth, pre):
            bound = np.uint64(((pre << 1) | 1) << (depth_leaf - depth - 1 + pack))
            return lo + int(np.searchsorted(states[lo:hi], bound))
    else:
        raw_states = array("Q")
        with open(prefix + ".states.u64", "rb") as f:
            raw_states.frombytes(f.read())
        raw_W = array("Q")
        with open(prefix + ".W.u64", "rb") as f:
            raw_W.frombytes(f.read())
        assert len(raw_states) == len(raw_W) and len(raw_W) > 0
        rev_w_tbl = [rev(i, w) for i in range(P)]
        rev_bk_tbl = [rev(i, bk) for i in range(L)]
        lmask = L - 1
        pairs = []
        maxW = 0
        for rs, wv in zip(raw_states, raw_W):
            keyA = rs >> w
            y = rs & mask
            c0 = keyA & mask
            c1 = (keyA >> w) & mask
            c2 = keyA >> (2 * w)
            rev_keyA = (rev_w_tbl[c0] << (2 * w)) | (rev_w_tbl[c1] << w) | rev_w_tbl[c2]
            tk = (rev_keyA << w) | (rev_bk_tbl[y & lmask] << pack) | (y >> bk)
            pairs.append((tk, wv))
            if wv > maxW:
                maxW = wv
        del raw_states, raw_W
        pairs.sort(key=lambda p: p[0])
        states = [p[0] for p in pairs]
        W = [p[1] for p in pairs]
        del pairs
        K = maxW >> 2
        wb = maxW.bit_length()
        def split(lo, hi, depth, pre):
            bound = ((pre << 1) | 1) << (depth_leaf - depth - 1 + pack)
            return bisect.bisect_left(states, bound, lo, hi)

    smask = (1 << pack) - 1

    mod = f"Stats.Sequences.CornerAutomaton.{name}"
    out = ROOT / name
    out.mkdir(parents=True, exist_ok=True)
    for f in out.glob("*.lean"):
        f.unlink()

    step = (f"stepEagerCorner {w} {w3} {bk} {S} {R} {K} {wb} {1 << wb} {L} {P} {P2} {P2w} {mask} {H} T_")

    def lit(lo, hi, depth, pre):
        if lo == hi:
            return "(leaf 0)"
        if depth == depth_leaf:
            v = 0
            for i in range(lo, hi):
                v |= int(W[i]) << ((int(states[i]) & smask) * wb)
            return f"(leaf {hex(v)})"
        mid = split(lo, hi, depth, pre)
        return f"(node {lit(lo, mid, depth + 1, pre << 1)} {lit(mid, hi, depth + 1, (pre << 1) | 1)})"

    def bits(depth, pre):
        return format(pre, f"0{depth}b") if depth else ""

    def where(depth, pre):
        if depth <= w3:
            return f"{w3 - depth} {rev(pre, depth)} {1 << depth}"
        low = depth - w3
        return f"{rev(pre >> low, w3)} {depth_leaf - depth} {rev(pre & ((1 << low) - 1), low)} {1 << low}"

    def at(depth, pre):
        ws = where(depth, pre).split()
        tr = f"T_{bits(depth, pre)}"
        return f"CA {ws[0]} {tr} {ws[1]} {ws[2]}" if depth <= w3 else f"CB {ws[0]} {ws[1]} {tr} {ws[2]} {ws[3]}"

    head = f"namespace Stats.Sequences.{name}\nopen Trie (node leaf)\n\n"
    foot = f"\nend Stats.Sequences.{name}\n"
    ndata, cur, cur_n = 0, [], 0

    def flush():
        nonlocal ndata, cur, cur_n
        (out / f"Data{ndata}.lean").write_text(
            "import Stats.Sequences.CornerAutomaton.EagerFast\n\n" + head + "\n".join(cur) + "\n" + foot)
        ndata, cur, cur_n = ndata + 1, [], 0

    table, evals, glue = [], [], []

    def emit(lo, hi, depth, pre, in_chunk):
        nonlocal cur, cur_n
        if lo == hi:
            return None
        nm = f"T_{bits(depth, pre)}"
        n = hi - lo
        is_chunk = n <= chunk and not in_chunk
        if ((in_chunk or is_chunk) and n <= SUB) or depth == depth_leaf:
            cur.append(f"def {nm} : Trie := {lit(lo, hi, depth, pre)}")
            cur_n += n
        else:
            mid = split(lo, hi, depth, pre)
            c0 = emit(lo, mid, depth + 1, pre << 1, in_chunk or is_chunk)
            c1 = emit(mid, hi, depth + 1, (pre << 1) | 1, in_chunk or is_chunk)
            line = f"def {nm} : Trie := node {c0 or '(leaf 0)'} {c1 or '(leaf 0)'}"
            if in_chunk or is_chunk:
                cur.append(line)
            else:
                table.append(line)
                kind = "A" if depth < w3 else "B"
                sub = [f"c_{bits(depth + 1, (pre << 1) | i)}" if c else
                       f"(c{kind}_empty {where(depth + 1, (pre << 1) | i)})"
                       for i, c in enumerate((c0, c1))]
                ws = where(depth, pre).split()
                if depth < w3:
                    proof = (f"cA_node (n := {w3 - depth - 1}) (z := {c0 or '(leaf 0)'}) "
                             f"(o := {c1 or '(leaf 0)'}) (pre := {ws[1]}) (wt := {ws[2]}) {sub[0]} {sub[1]}")
                else:
                    d, tpre, twt = (ws[1], 0, 1) if depth == w3 else (ws[0], ws[2], ws[3])
                    proof = (f"cB_node (d := {d}) (n := {depth_leaf - depth - 1}) (z := {c0 or '(leaf 0)'}) "
                             f"(o := {c1 or '(leaf 0)'}) (pre := {tpre}) (wt := {twt}) {sub[0]} {sub[1]}")
                    if depth == w3:
                        proof = f"cA_leaf ({proof})"
                glue.append(f"theorem c_{bits(depth, pre)} : {at(depth, pre)} :=\n  {proof}")
        if is_chunk:
            kind = "A" if depth <= w3 else "B"
            evals.append(f"theorem c_{bits(depth, pre)} : {at(depth, pre)} := c{kind}_all (by decide +kernel)")
        if (is_chunk or not in_chunk) and cur_n >= DATA_STATES:
            flush()
        return nm

    sys.setrecursionlimit(20000)
    emit(0, len(states), 0, 0, False)
    if cur:
        flush()

    par = f"{wb} {1 << wb} {pack - 2}"
    ntab = max(1, (len(table) + PART - 1) // PART)
    for i in range(ntab - 1):
        imp = (f"import {mod}.Nodes{i - 1}\n" if i else
               "".join(f"import {mod}.Data{j}\n" for j in range(ndata)))
        (out / f"Nodes{i}.lean").write_text(
            imp + "\n" + head + "\n".join(table[i * PART:(i + 1) * PART]) + "\n" + foot)

    (out / "Table.lean").write_text(
        (f"import {mod}.Nodes{ntab - 2}\n" if ntab > 1 else
         "".join(f"import {mod}.Data{i}\n" for i in range(ndata))) + "\n" + head
        + "\n".join(table[(ntab - 1) * PART:]) + "\n\n"
        + f"local notation \"Φ\" => {step}\n\n"
        + "theorem F_zero (d a p i : Nat) : Φ d a p i 0 = 0 := rfl\n\n"
        + f"def CA (n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkA {bk} {pack} {wb} Φ n tr pre wt\n\n"
        + f"def CB (d n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkB {pack} {wb} (Φ d) n tr pre wt\n\n"
        + "theorem cA_all {n : Nat} {tr : Trie} {pre wt : Nat}\n"
        + f"    (h : allA {par} {bk} Φ n tr pre wt = 0) : CA n tr pre wt :=\n"
        + "  chunkA_of_all rfl rfl F_zero _ _ _ _ h\n\n"
        + "theorem cB_all {d n : Nat} {tr : Trie} {pre wt : Nat}\n"
        + f"    (h : allB {par} (Φ d) n tr pre wt = 0) : CB d n tr pre wt :=\n"
        + "  chunkB_of_all rfl rfl (F_zero d) _ _ _ _ h\n\n"
        + "theorem cA_node {n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CA n z pre (wt * 2))\n"
        + "    (h1 : CA n o (pre + wt) (wt * 2)) : CA (n + 1) (node z o) pre wt :=\n"
        + "  chunkA_node h0 h1\n\n"
        + "theorem cB_node {d n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CB d n z pre (wt * 2))\n"
        + "    (h1 : CB d n o (pre + wt) (wt * 2)) : CB d (n + 1) (node z o) pre wt :=\n"
        + "  chunkB_node h0 h1\n\n"
        + "theorem cA_empty (n pre wt : Nat) : CA n (leaf 0) pre wt := chunkA_empty F_zero n pre wt\n\n"
        + "theorem cB_empty (d n pre wt : Nat) : CB d n (leaf 0) pre wt := chunkB_empty (F_zero d) n pre wt\n\n"
        + f"theorem cA_leaf {{tr : Trie}} {{pre wt : Nat}} (h : CB pre {bk} tr 0 1) : CA 0 tr pre wt :=\n"
        + "  chunkA_leaf h\n" + foot)

    nfiles = (len(evals) + checks - 1) // checks
    for i in range(nfiles):
        (out / f"Check{i}.lean").write_text(
            f"import {mod}.Table\n\n" + head + "\n".join(evals[i * checks:(i + 1) * checks]) + "\n" + foot)

    nglue = max(1, (len(glue) + PART - 1) // PART)
    for i in range(nglue - 1):
        imp = (f"import {mod}.Glue{i - 1}\n" if i else
               "".join(f"import {mod}.Check{j}\n" for j in range(nfiles)))
        (out / f"Glue{i}.lean").write_text(
            imp + "\n" + head + "\n".join(glue[i * PART:(i + 1) * PART]) + "\n" + foot)
    glue = glue[(nglue - 1) * PART:]

    q_trunc = (2 * R * 10**9) // S
    rate_trunc = f"{q_trunc // 10**9}.{q_trunc % 10**9:09d}"

    (ROOT / f"{name}.lean").write_text(
        (f"import {mod}.Glue{nglue - 2}\n" if nglue > 1 else
         "".join(f"import {mod}.Check{i}\n" for i in range(nfiles))) + f"""
/-!
# Eager-contraction balanced corner certificate of width W = {2 * w} (leg length w = {w})

Generated by `scripts/corner_automaton/gen_lean_eager.py`; do not edit by hand.
{len(states)} stored canonical balanced states, S = {S}, R = {R}, K = {K}, truncated 2R/S = {rate_trunc}.
-/

""" + head + "\n".join(glue) + f"""

theorem cert : EagerCornerCert {w} {S} {R} {K}
    (memCorner {w} {w3} {bk} {wb} {1 << wb} {L} {P} {mask} T_)
    (uCorner {w3} {bk} {wb} {1 << wb} {L} {P} {mask} T_) :=
  eagerCornerCert_of_checkF (kk := {pack}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c_

theorem start : ∀ x y, x.length = {w} → y.length = {w} →
    memCorner {w} {w3} {bk} {wb} {1 << wb} {L} {P} {mask} T_ x y
      (List.replicate {w} 0) (List.replicate {w} 0) :=
  start_of_cornerCheckF (by decide) (by decide) (by decide) (by decide +kernel)

/-- Finite diagonal-maximum lower bound (lifted via `EagerCornerCert.lower`).
Truncated rate `2 * {R} / {S} = {rate_trunc}`. -/
theorem lower_bound (n m : Nat) (h : n + {w} ≤ m) :
    2 ^ (2 * m) * ((2 ^ {w} * {R}) * n) ≤
      (2 ^ {w} * {S}) * (sumStr 2 m fun X => sumStr 2 m fun Y =>
        diagMax (n + {2 * w}) fun i j => lcs (X.take i) (Y.take j)) +
      2 ^ (2 * m) * (2 ^ {w} * {K} + 2 ^ ({w} - 1) * {S} + {w} * 2 ^ {w} * {R}) :=
  cert.lower start n m h

/-- Asymptotic lower bound on expected LCS length `E[L_m] / m` completely inside Lean 4 core:
for every rational `p / q < 2 * {R} / {S}` (truncated `{rate_trunc}`), eventually `E[L_m] / m ≥ p / q`. -/
theorem asymptotic_lower {{p q : Nat}} (hq : 0 < q) (hlt : p * {S} < 2 * {R} * q) :
    ∃ N, ∀ m, N ≤ m → p * 2 ^ (2 * m) * m ≤ q * total 2 m :=
  cert.asymptotic_total_lower start (by decide) hq hlt
""" + foot)

    print(f"{name}: W={2*w} (w={w}) states={len(states)} S={S} R={R} K={K} trunc_rate={rate_trunc} "
          f"pack={pack} bk={bk} wb={wb} evaluations={len(evals)} "
          f"data_files={ndata} check_files={nfiles}")


if __name__ == "__main__":
    main()
