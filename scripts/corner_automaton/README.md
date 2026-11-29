# Balanced Corner Automaton (`corner-mem`, `corner-kary`, C++ verifiers, Lean 4 formalization)

Solvers, independent exact C++17 verifiers, and Lean 4 certificate generators for the **Balanced
Corner Automaton** (`UpRightL(w, w)`, diagonal band width `W = 2*w`) for certified lower bounds on
the Chvátal–Sankoff constants $\gamma_k$ ($k = 2, 3, 4$).

## Components

1. **`corner-mem/`** (zero-dependency Rust, binary $k = 2$):
   Bit-packed `EagerCorner` solver storing only balanced choice states (`popcount(dv) == popcount(dh)`)
   under Klein-4 symmetry + two-sided `Lead1s` dead-letter erasure.
   - External partitioned level-by-level BFS (`PARTS=1..256`) with read-only streaming late-level tail filter.
   - Dense-bucket Global Elias-Fano index (`1.78 B/state` at `W = 24`).
   - 24-bit byte-aligned atomic potentials (`3.00 B/state`; `4.78 B/state` static arrays, `5.15 B/state` peak RSS at `W = 24`) with per-popcount offsets `off[0..=w]`.
   - In-place Gauss-Seidel (Phase 1 coarse -> `refine` -> Phase 2 fine -> Phase 3 `repair`) + read-only exact 64-bit integer certification pass.
2. **`corner-kary/`** (zero-dependency Rust, $k \in \{2, 3, 4\}$):
   Single-step balanced-band (`sh - sv in {0, 1}`) solver under $S_k \times \mathbb{Z}_2$ + two-sided
   `Lead1s` canonicalization, with two-bitplane Myers updates, per-bucket active-letter Elias-Fano
   indexing, and aperiodicity damping (`alpha = 0.75`).
3. **`checker/corner_checker.cpp` and `checker/corner_kary_checker.cpp`** (independent C++17 + OpenMP verifiers):
   Zero-extra-RAM read-only `mmap` verifiers sharing no code with the solvers. Each validates all
   header/directory/index invariants from scratch, runs a plain scalar LCS DP recurrence (no Myers
   bit-parallel tricks), checks start-state completeness and strict canonicality, and verifies the
   exact Bellman inequality for every state in 128-bit integer arithmetic (`test_checker.sh`,
   `test_kary_checker.sh`).
4. **`single_step_solver.cpp`, `export_ecert.cpp`, `export_kcert.cpp`, `gen_lean{,_eager,_kary}.py`**:
   Lean 4 kernel certificate pipeline emitting chunked Lean 4 modules verified by `decide +kernel`
   in Lean 4.36.0 (core library only, no Mathlib, no `sorry`, no `native_decide`, standard axioms
   `[propext, Classical.choice, Quot.sound]`).

## Certified Results (All Decimals Truncated)

### Independent C++ Verifiers (`corner-mem` / `corner-kary` + `corner_*_checker`, `S = 2^30`)

| `k` | Width `W` (`w`) | Stored states | Exact `R` (`S = 2^30`) | Truncated bound | Solve RSS / wall | C++ checker |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 16 (8) | `2,343,562` | `426,427,300` | `0.794282741` | `0.06 GiB` / `4.9s` | PASS (`0.1s`) |
| 2 | 18 (9) | `17,155,784` | `427,482,178` | `0.796247605` | `0.31 GiB` / `16s` | PASS (`0.6s`) |
| 2 | 20 (10) | `123,321,343` | `428,328,928` | `0.797824800` | `0.81 GiB` / `172.9s` | PASS (`4.0s`) |
| 2 | 22 (11) | `871,104,657` | `429,023,482` | `0.799118507` | `5.99 GiB` / `1393.7s` | PASS (`31.8s`) |
| **2** | **24 (12)** | **`6,051,259,926`** | **`429,603,489`** | **`0.800198854`** | **`29.04 GiB` / `15064.0s`** | **PASS (`266.0s`)** |
| 3 | 10 (5) | `130,350` | `733,210,826` | `0.682855794` | `0.01 GiB` / `2.6s` | PASS (`0.01s`) |
| 3 | 12 (6) | `1,951,219` | `738,592,185` | `0.687867575` | `0.07 GiB` / `27s` | PASS (`0.07s`) |
| 3 | 14 (7) | `28,694,563` | `743,562,521` | `0.692496561` | `0.80 GiB` / `5.2m` | PASS (`0.79s`) |
| **3** | **16 (8)** | **`415,473,337`** | **`746,843,079`** | **`0.695551819`** | **`4.01 GiB` / `40.7m`** | **PASS (`8.67s`)** |
| 4 | 10 (5) | `435,473` | `659,611,259` | `0.614310855` | `0.04 GiB` / `8.3s` | PASS (`0.06s`) |
| 4 | 12 (6) | `10,705,767` | `666,701,647` | `0.620914294` | `0.32 GiB` / `2.4m` | PASS (`0.75s`) |
| **4** | **14 (7)** | **`260,436,573`** | **`671,754,434`** | **`0.625620068`** | **`3.17 GiB` / `35.5m`** | **PASS (`15.3s`)** |

Archived certificate SHA-256 checksums (`https://doi.org/10.5281/zenodo.24492459`):
- `w22.ecert` (`3.81 GiB`): `053070b6d5dcd4ca56b09414185f37b993864843b86bb9f8ec176a6634c2ea8e`
- `w24.ecert` (`27.35 GiB`): `16e42a929577f3078f8e44824e9aaaad0176c185af7641e28af975b0d784d4b2`
- `k3w8.kcert` (`2.71 GiB`): `7f976c9195624b028495ee194f9235b2814cba871d2fd0d58861cb4ba5d6cdf7`
- `k4w7.kcert` (`1.70 GiB`): `616f8e31b407427c88697e09847679faf4f98791ec24e459351e195474648688`

### Lean 4 Kernel-Checked Instances (`Stats/Sequences/CornerAutomaton/`)

| Instance | Track (`k`, mode) | Width `W` (`w`) | Stored states | Exact rate | Truncated | Build / Status | Axioms |
|---|---|---:|---:|---:|---:|---|---|
| `C8` | $k=2$, single-step | 8 (4) | `1,573` | `2*407,233 / 2^20` | `0.776735305` | `2.0s` (`Stats`) | `propext, Classical.choice, Quot.sound` |
| `C12` | $k=2$, single-step | 12 (6) | `96,819` | `2*1,653,425 / 2^22` | `0.788414478` | `28.7s` (`StatsCertificates`) | `propext, Classical.choice, Quot.sound` |
| **`C16`** | **$k=2$, single-step** | **16 (8)** | **`5,524,553`** | **`2*6,662,927 / 2^24`** | **`0.794282793`** | **`63m36s` wall (32 cores); regenerate** | **`propext, Classical.choice, Quot.sound`** |
| `E8` | $k=2$, eager | 8 (4) | `717` | `2*407,234 / 2^20` | `0.776737213` | `2.0s` (`Stats`) | `propext, Classical.choice, Quot.sound` |
| `E12` | $k=2$, eager | 12 (6) | `41,590` | `2*413,356 / 2^20` | `0.788414001` | `73s` (`StatsCertificates`) | `propext, Classical.choice, Quot.sound` |
| **`E16`** | **$k=2$, eager** | **16 (8)** | **`2,343,562`** | **`2*6,662,926 / 2^24`** | **`0.794282674`** | **`34m30s` wall (32 cores); regenerate** | **`propext, Classical.choice, Quot.sound`** |
| `K3W6` | $k=3$, single-step | 6 (3) | `548` | `692,788 / 2^20` | `0.660694122` | `3s` (`Stats`) | `propext, Classical.choice, Quot.sound` |
| `K4W6` | $k=4$, single-step | 6 (3) | `751` | `615,399 / 2^20` | `0.586890220` | `4s` (`Stats`) | `propext, Classical.choice, Quot.sound` |

(All instances verify both `lower_bound` and `asymptotic_lower` via `DiagLimit.lean` / `KaryDiagLimit.lean`. `C16` and `E16` surpass the previous Lean-kernel record `B15C6` (`0.793999174`, `110,811,738` states) with **20×–47× fewer states**.)

## Reproducing

### Build and run `corner-mem` + `corner_checker`

```bash
cd scripts/corner_automaton/corner-mem
RUSTFLAGS="-C target-cpu=native" cargo build --release
SELFTEST=1 ./target/release/corner-mem

cd ../checker
g++ -O3 -march=native -fopenmp -std=c++17 -o corner_checker corner_checker.cpp
./test_checker.sh

# Example: W = 24 (w = 12) -> 2R/S = 0.800198854 (~29 GB peak RAM, ~4.2h on 32 cores)
cd ..
PARTS=256 INDEX=/tmp/w24.efidx CKPT=/tmp/w24.ckpt CERT=/tmp/w24.ecert WORK_DIR=/tmp/bfs_w24 \
  ./corner-mem/target/release/corner-mem 12 30 1e-8
./checker/corner_checker /tmp/w24.ecert
```

### Build and kernel-check a Lean 4 certificate

```bash
cd scripts/corner_automaton
g++ -O3 -march=native -fopenmp -std=c++17 -o single_step_solver single_step_solver.cpp
./single_step_solver 8 24 /tmp/c16
cd ../..
python3 scripts/corner_automaton/gen_lean.py /tmp/c16,8,24,6662927 C16 2048 5 40
lake build Stats.Sequences.CornerAutomaton.C16
```
