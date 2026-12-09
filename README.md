# Certified Lower Bounds Above 0.8 for the Chvátal–Sankoff Constant via a Symmetric Dynamic-Programming Automaton

> **Continued in [zfrzr/certified-combinatorics](https://github.com/zfrzr/certified-combinatorics)** ([`projects/chvatal-sankoff`](https://github.com/zfrzr/certified-combinatorics/tree/chvatal-sankoff/v1/projects/chvatal-sankoff), tag `chvatal-sankoff/v1`, same content). This repository stays as it is, because the paper cites it; later work, and the shared Lean library, are developed there.

Formal Lean 4 proofs, solvers, standalone exact verifiers, and manuscript for:

> **Zachary Frazier**, *Certified lower bounds above 0.8 for the Chvátal–Sankoff constant via a symmetric dynamic-programming automaton*, Hexagon preprint [hexagon:2612.00653v1](https://hexagonmath.org/2612.00653v1), 2026.

- **Preprint (Hexagon):** <https://hexagonmath.org/2612.00653v1> ([PDF](https://hexagonmath.org/pdf/2612.00653v1))
- **Paper (release [`corner-automata-2026`](https://github.com/zfrzr/chvatal-sankoff/releases/tag/corner-automata-2026)):** [`docs/paper/paper.pdf`](docs/paper/paper.pdf) ([source](docs/paper/paper.tex))
- **Archived large certificates (Zenodo):** <https://doi.org/10.5281/zenodo.24492459>

---

## Headline Certified Lower Bounds

All decimal values are **floor-truncated** (never rounded).

| Alphabet $k$ | Certified lower bound on $\gamma_k$ | Exact rational rate | States | Verification tier |
|---:|---:|---|---:|---|
| $k=2$ | **0.800198854** | $2 \cdot 429{,}603{,}489 / 2^{30}$ | 6,051,259,926 | Standalone 128-bit C++17 verifier (`w24.ecert`) |
| $k=2$ | 0.799118507 | $2 \cdot 429{,}023{,}482 / 2^{30}$ | 871,104,657 | Standalone 128-bit C++17 verifier (`w22.ecert`) |
| $k=2$ | **0.794282793** | $2 \cdot 6{,}662{,}927 / 2^{24}$ | 5,524,553 | **Lean 4 kernel** (`C16`, regenerated) |
| $k=2$ | 0.794282674 | $2 \cdot 6{,}662{,}926 / 2^{24}$ | 2,343,562 | **Lean 4 kernel** (`E16`, regenerated) |
| $k=3$ | **0.695551819** | $746{,}843{,}079 / 2^{30}$ | 415,473,337 | Standalone 128-bit C++17 verifier (`k3w8.kcert`) |
| $k=4$ | **0.625620068** | $671{,}754{,}434 / 2^{30}$ | 260,436,573 | Standalone 128-bit C++17 verifier (`k4w7.kcert`) |

---

## Lean 4 Formalization (Core Library Only)

The Lean 4 development (`leanprover/lean4:v4.36.0`, **zero Mathlib dependency**, zero `sorry`, zero `native_decide`) formalizes every soundness theorem and rational limit bridge used in the paper:

- **LCS foundations:** `Stats/Sequences/LCS/{Defs,Basic}.lean`, `Sum.lean`, `Expected.lean`
- **Single-step binary corners (Theorem 4.2 & Prop. 3.8):** `Stats/Sequences/CornerAutomaton/{Sound,Fast}.lean`, `RowAutomaton/DiagLimit.lean`
- **Eager balance contraction (Lemma 4.4):** `Stats/Sequences/CornerAutomaton/{Eager,EagerFast}.lean`
- **$k$-ary corners & general $k$-ary rational fourth-moment limit bridge (Prop. 6.1 & Prop. 8.1):** `Stats/Sequences/CornerAutomaton/{KaryDiagLimit,KarySound,KaryFast}.lean`

### Kernel-checked instances in this repository

| Instance | Track | Width $W$ ($w$) | States | Certified rate | Build target |
|---|---|---:|---:|---:|---|
| `C8` | Binary single-step | 8 (4) | 1,573 | `0.776735305` | `lake build` (`Stats`) |
| `E8` | Binary eager | 8 (4) | 717 | `0.776737213` | `lake build` (`Stats`) |
| `K3W6` | Ternary ($k=3$) | 6 (3) | 548 | `0.660694122` | `lake build` (`Stats`) |
| `K4W6` | Quaternary ($k=4$) | 6 (3) | 751 | `0.586890220` | `lake build` (`Stats`) |
| `C12` | Binary single-step | 12 (6) | 96,819 | `0.788414478` | `lake build StatsCertificates` |
| `E12` | Binary eager | 12 (6) | 41,590 | `0.788414001` | `lake build StatsCertificates` |
| `C16` | Binary single-step | 16 (8) | 5,524,553 | `0.794282793` | Regenerate (gitignored; 63.6 min on 32 cores) |
| `E16` | Binary eager | 16 (8) | 2,343,562 | `0.794282674` | Regenerate (gitignored; 34.5 min on 32 cores) |

### Quick start: verify all Lean proofs and axioms

```bash
lake build                                  # Builds Stats (all soundness proofs + C8, E8, K3W6, K4W6)
lake build StatsCertificates                # Adds C12 and E12
lake env lean scripts/AxiomCheck.lean       # Verifies only [propext, Classical.choice, Quot.sound]
```

Every theorem printed by `scripts/AxiomCheck.lean` depends only on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Independent C++17 Verification of Large Certificates

The solvers (`corner-mem`, `corner-kary`, `single_step_solver.cpp`), Lean exporters/generators (`export_ecert.cpp`, `export_kcert.cpp`, `gen_lean*.py`), sanitizer regression suites (`checker/test_checker.sh`, `checker/test_kary_checker.sh`), and standalone 128-bit exact verifiers (`checker/corner_checker.cpp`, `checker/corner_kary_checker.cpp`) live under [`scripts/corner_automaton/`](scripts/corner_automaton/README.md).

To run the UBSan/ASan verifier regression suites and check downloaded Zenodo certificates directly without rerunning the solvers:

```bash
cd scripts/corner_automaton/checker
./test_checker.sh
./test_kary_checker.sh

g++ -O3 -march=native -fopenmp -std=c++17 -o corner_checker corner_checker.cpp
g++ -O3 -march=native -fopenmp -std=c++17 -o corner_kary_checker corner_kary_checker.cpp

./corner_checker /path/to/w24.ecert         # Verifies gamma_2 >= 0.800198854 (~266 s)
./corner_kary_checker /path/to/k3w8.kcert   # Verifies gamma_3 >= 0.695551819 (~8.7 s)
./corner_kary_checker /path/to/k4w7.kcert   # Verifies gamma_4 >= 0.625620068 (~15.3 s)
```

See [`scripts/corner_automaton/README.md`](scripts/corner_automaton/README.md) for full reproduction commands (including regenerating `C16` and `E16` in Lean 4, running `corner-mem`/`corner-kary`, and SHA-256 digests).

---

## Repository Layout

```text
├── LICENSE                             # Apache License 2.0
├── Stats.lean                          # Default Lean library (foundations, soundness, small instances)
├── StatsCertificates.lean              # Medium Lean certificate instances (C12, E12)
├── Stats/Sequences/
│   ├── LCS/, Sum.lean, Expected.lean   # Pure-Nat LCS specification and string sums
│   ├── LowerBound/, RowAutomaton/      # Shared trie helpers & binary fourth-moment DiagLimit
│   └── CornerAutomaton/                # Sound, Fast, Eager, EagerFast, Kary{DiagLimit,Sound,Fast}
│                                       # + kernel-checked instances C8, C12, E8, E12, K3W6, K4W6
├── scripts/
│   ├── AxiomCheck.lean                 # Axiom audit for all exported theorems
│   └── corner_automaton/               # Rust solvers, standalone C++ verifiers, Lean generators
└── docs/
    └── paper/                          # Manuscript (paper.tex, paper.pdf, elsarticle.cls)
```

---

## License

Copyright 2026 Zachary Frazier. Released under the [Apache License 2.0](LICENSE).
