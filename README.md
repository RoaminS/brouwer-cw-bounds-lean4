# Formal Lean 4 Upper Bounds for Binary Constant-Weight Codes (`A(n, d, w)`)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the Johnson-scheme Hahn-polynomial Delsarte linear-programming bound, pattern-count integrality cuts, complementation and monotonicity theorems, Johnson recursion, and **39 explicit upper-bound theorems** certifying **37 strict upper-bound improvements** relative to Andries Brouwer's public `A(n, d, w)` table ([aeb.win.tue.nl/codes/Andw.html](https://aeb.win.tue.nl/codes/Andw.html), snapshot December 12, 2026; cumulative reduction of **2,057 codewords**, no interval closed).

| Selected $(n, d, w)$ | Brouwer snapshot (2026-12-12) | Certified upper bound | Gain | Lean theorem |
|---:|---:|---:|---:|:---|
| $(28, 6, 11)$ | 29,484–104,230 | **103,232** | 998 | `cw_28_6_11` |
| $(26, 6, 11)$ | 12,724–42,017 | **41,483** | 534 | `cw_26_6_11` |
| $(27, 6, 11)$ | 19,344–66,078 | **65,756** | 322 | `cw_27_6_11` |
| $(26, 6, 13)$ | 16,378–61,174 | **61,120** | 54 | `cw_26_6_13_J` |
| $(25, 6, 11)$ | 8,761–24,630 | **24,591** | 39 | `cw_25_6_11` |

## Scope and Honesty Notes

- **45 comparator declarations**: 6 structural theorems (`johnson`, `mono_length`, `mono_distance`, `complement_cw`, `delsarte_identity`, `delsarte`) plus 39 explicit constant-weight upper-bound theorems (36 direct strengthened Hahn/pattern certificates + 3 Johnson-recursion tightenings covering 37 distinct cells across $d \in \{6, 10, 12, 14\}$).
- **No lower-bound or bibliographic priority claims**: Lower bounds listed in `deliverable/brouwer_updates_v1.csv` are quoted from the 2026-12-12 snapshot only. Improvements are measured strictly relative to that snapshot without claiming exhaustive bibliographic priority over unmerged SDP or literature bounds.
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `ConstantWeight.lean`, `ConstantWeight/*.lean`). `Challenge.lean` (144 lines, 4.5 KiB) intentionally contains **45 deliberate `sorry` placeholders** as the Palomar audit surface.

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (45 declarations)
lake comparator --config comparator.json

# 3. Independently verify all 36 integer certificates, 3 Johnson steps, and 180 mutation tests
python3 -B deliverable/check_certificates_v1.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- Full 37-cell CSV table: [`deliverable/brouwer_updates_v1.csv`](deliverable/brouwer_updates_v1.csv)
- 36 exact integer certificates: [`deliverable/certs_v2.json`](deliverable/certs_v2.json)
- Standalone Python verifier: [`deliverable/check_certificates_v1.py`](deliverable/check_certificates_v1.py)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
