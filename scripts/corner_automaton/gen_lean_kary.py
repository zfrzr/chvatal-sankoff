"""Write a k-ary (1 <= k <= 4) balanced corner certificate as Lean 4 files checked by the kernel.

usage: python3 scripts/corner_automaton/gen_lean_kary.py PREFIX,K_ALPHA,W_HALF,S,R NAME [CHUNK=512 [PACK [CHECKS=64]]]

PREFIX.states.u64 and PREFIX.W.u64 are produced by `export_kcert` from a `.kcert` file.
Writes Stats/Sequences/CornerAutomaton/NAME.lean and NAME/{Data*,Nodes*,Table,Check*,Glue*}.lean.
"""
import argparse
from array import array
import bisect
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "Stats" / "Sequences" / "CornerAutomaton"
SUB = 256
DATA_STATES = 32768
PART = 8000


def main():
    ap = argparse.ArgumentParser(description="Emit Lean 4 k-ary corner certificate.")
    ap.add_argument("cert", help="PREFIX,K_ALPHA,W_HALF,S,R")
    ap.add_argument("name", help="Target module name under Stats/Sequences/CornerAutomaton/")
    ap.add_argument("chunk", nargs="?", type=int, default=512)
    ap.add_argument("pack", nargs="?", type=int, default=None)
    ap.add_argument("checks", nargs="?", type=int, default=64)
    args = ap.parse_args()

    prefix, ka_, w_, s_, r_ = args.cert.split(",")
    ka = int(ka_)
    w = int(w_)
    S = int(s_)
    R = int(r_)
    name = args.name
    chunk = args.chunk
    w2 = 2 * w
    w4 = 4 * w
    pack = args.pack if args.pack is not None else min(w2, 8, chunk.bit_length() - 1)
    checks = args.checks

    assert 1 <= ka <= 4 and 2 <= pack <= w2 and (1 << pack) <= chunk
    bk = w2 - pack
    depth_leaf = w4 + bk
    P = 1 << w
    P2 = P * P
    Q = 1 << w2
    Qmask = Q - 1
    H = 1 << (w - 1)
    Q4 = 1 << (2 * (w - 1))
    L = 1 << bk

    def rev(x, n):
        return int(format(x, f"0{n}b")[::-1], 2) if n else 0

    raw_states = array("Q")
    with open(prefix + ".states.u64", "rb") as f:
        raw_states.frombytes(f.read())
    raw_W = array("Q")
    with open(prefix + ".W.u64", "rb") as f:
        raw_W.frombytes(f.read())
    assert len(raw_states) == len(raw_W) and len(raw_W) > 0

    lmask = L - 1
    pairs = []
    maxW = 0
    for rs, wv in zip(raw_states, raw_W):
        keyA = rs >> w2
        y = rs & Qmask
        tk = (rev(keyA, w4) << w2) | (rev(y & lmask, bk) << pack) | (y >> bk)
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
    smask = (1 << pack) - 1

    def split(lo, hi, depth, pre):
        bound = ((pre << 1) | 1) << (depth_leaf - depth - 1 + pack)
        return bisect.bisect_left(states, bound, lo, hi)

    mod = f"Stats.Sequences.CornerAutomaton.{name}"
    out = ROOT / name
    out.mkdir(parents=True, exist_ok=True)
    for f in out.glob("*.lean"):
        f.unlink()

    step = (f"stepKaryCorner {ka} {w} {w4} {bk} {S} {R} {K} {wb} {1 << wb} {L} {P} {P2} {H} {Q4} T_")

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
        if depth <= w4:
            return f"{w4 - depth} {rev(pre, depth)} {1 << depth}"
        low = depth - w4
        return f"{rev(pre >> low, w4)} {depth_leaf - depth} {rev(pre & ((1 << low) - 1), low)} {1 << low}"

    def at(depth, pre):
        ws = where(depth, pre).split()
        tr = f"T_{bits(depth, pre)}"
        return f"CA {ws[0]} {tr} {ws[1]} {ws[2]}" if depth <= w4 else f"CB {ws[0]} {ws[1]} {tr} {ws[2]} {ws[3]}"

    head = f"namespace Stats.Sequences.{name}\nopen Trie (node leaf)\n\n"
    foot = f"\nend Stats.Sequences.{name}\n"
    ndata, cur, cur_n = 0, [], 0

    def flush():
        nonlocal ndata, cur, cur_n
        (out / f"Data{ndata}.lean").write_text(
            "import Stats.Sequences.CornerAutomaton.KaryFast\n\n" + head + "\n".join(cur) + "\n" + foot)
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
                kind = "A" if depth < w4 else "B"
                sub = [f"c_{bits(depth + 1, (pre << 1) | i)}" if c else
                       f"(c{kind}_empty {where(depth + 1, (pre << 1) | i)})"
                       for i, c in enumerate((c0, c1))]
                ws = where(depth, pre).split()
                if depth < w4:
                    proof = (f"cA_node (n := {w4 - depth - 1}) (z := {c0 or '(leaf 0)'}) "
                             f"(o := {c1 or '(leaf 0)'}) (pre := {ws[1]}) (wt := {ws[2]}) {sub[0]} {sub[1]}")
                else:
                    d, tpre, twt = (ws[1], 0, 1) if depth == w4 else (ws[0], ws[2], ws[3])
                    proof = (f"cB_node (d := {d}) (n := {depth_leaf - depth - 1}) (z := {c0 or '(leaf 0)'}) "
                             f"(o := {c1 or '(leaf 0)'}) (pre := {tpre}) (wt := {twt}) {sub[0]} {sub[1]}")
                    if depth == w4:
                        proof = f"cA_leaf ({proof})"
                glue.append(f"theorem c_{bits(depth, pre)} : {at(depth, pre)} :=\n  {proof}")
        if is_chunk:
            kind = "A" if depth <= w4 else "B"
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

    q_trunc = (R * 10**9) // S
    rate_trunc = f"{q_trunc // 10**9}.{q_trunc % 10**9:09d}"

    (ROOT / f"{name}.lean").write_text(
        (f"import {mod}.Glue{nglue - 2}\n" if nglue > 1 else
         "".join(f"import {mod}.Check{i}\n" for i in range(nfiles))) + f"""
/-!
# {ka}-ary balanced corner certificate of width W = {2 * w} (leg length w = {w})

Generated by `scripts/corner_automaton/gen_lean_kary.py`; do not edit by hand.
{len(states)} stored canonical states, k = {ka}, S = {S}, R = {R}, K = {K}, truncated R/S = {rate_trunc}.
-/

""" + head + "\n".join(glue) + f"""

theorem cert : KaryCornerCert {ka} {S} {R} {K}
    (memKary {ka} {w} {w4} {bk} {wb} {1 << wb} {L} {P} T_)
    (uKary {ka} {w} {w4} {bk} {wb} {1 << wb} {L} {P} T_) :=
  karyCornerCert_of_checkF (kk := {pack}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c_

theorem start : ∀ x y : List (Fin {ka}), x.length = {w} → y.length = {w} →
    memKary {ka} {w} {w4} {bk} {wb} {1 << wb} {L} {P} T_ x y
      (List.replicate {w} 0) (List.replicate {w} 0) :=
  start_of_karyCheckF (by decide +kernel)

/-- Finite diagonal-maximum lower bound over `Fin {ka}` (Proposition 8.1).
Truncated rate `{R} / {S} = {rate_trunc}`. -/
theorem lower_bound (n m : Nat) (h : n + {w} ≤ m) :
    {ka} ^ (2 * m) * ({R} * n) ≤
      2 * {S} * (sumStr {ka} m fun X => sumStr {ka} m fun Y =>
        diagMax (n + {2 * w}) fun i j => lcs (X.take i) (Y.take j)) +
      {ka} ^ (2 * m) * {K} :=
  cert.lower {w} start n m h

/-- Asymptotic lower bound on expected {ka}-ary LCS length `E[L_{{m,{ka}}}] / m` completely inside
Lean 4 core: for every rational `p / q < {R} / {S}` (truncated `{rate_trunc}`), eventually
`E[L_{{m,{ka}}}] / m ≥ p / q`. -/
theorem asymptotic_lower {{p q : Nat}} (hq : 0 < q) (hlt : p * {S} < {R} * q) :
    ∃ N, ∀ m, N ≤ m → p * {ka} ^ (2 * m) * m ≤ q * total {ka} m :=
  cert.asymptotic_total_lower {w} start (by decide) (by decide) hq hlt
""" + foot)

    print(f"{name}: k={ka} W={2*w} (w={w}) states={len(states)} S={S} R={R} K={K} trunc_rate={rate_trunc} "
          f"pack={pack} bk={bk} wb={wb} evaluations={len(evals)} "
          f"data_files={ndata} check_files={nfiles}")


if __name__ == "__main__":
    main()
