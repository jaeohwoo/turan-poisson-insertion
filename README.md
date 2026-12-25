# Improving de Caen's bound for Turán systems via Poisson insertion

Companion repository for the paper *Improving de Caen's bound for Turán systems via Poisson insertion* by Jae Oh Woo.

**Paper:** [arXiv:2612.38780](https://arxiv.org/abs/2612.38780)

It contains two independent checks of the paper:

| Folder | What it checks |
|---|---|
| [`certificates/`](certificates/) | Exact rational-arithmetic programs behind the computational steps, including the certified triple-system bounds `t_*(3) ≥ 12500/35907 ≈ 0.34812` (Section 7) and `t_*(3) ≥ 40/111 ≈ 0.36036` (Section 8). |
| [`lean/`](lean/) | A Lean 4 formalization of Sections 2–7 and 9: the general-`r` main theorem and the triple constant `12500/35907` (Theorem 1.1, finite form, with the Section 7 certificate rechecked by the Lean kernel), and the conditional results of Section 9 (Theorem 9.1, Corollary 9.5). No `sorry`; only the standard axioms. Section 8 (`40/111`), Theorem 9.7 and Theorem 9.9 are not formalized. |

## Certificates

The programs use only the Python standard library (Python 3.10 or later). Every decision is made in exact rational arithmetic (`fractions.Fraction`); floating point is used only for printing. The checks are `assert` statements, so **do not run with `-O`**.

```bash
cd certificates
for f in *.py; do python3 "$f"; done
```

The sharper triple constant `t_*(3) ≥ 40/111 ≈ 0.36036` (Section 8 of the paper) is certified by an integer interval computation in C++17 with 128-bit integers (about 35 seconds; keep assertions enabled):

```bash
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all palm_036_certificate.cpp -o palm_check && ./palm_check
```

This computation and Section 8 are not part of the Lean formalization, which covers the constant `12500/35907`.

| Program | Expected last line |
|---|---|
| `star_cert.py` | `bound 12500/35907 0.3481215361907149` |
| `coupling_cert.py` | `alpha lower, rho upper, error upper, w lower, bound lower: ...` |
| `scale_test.py` | `All scale inequalities passed for 3 <= r <= 100.` |
| `audit.py`, `cavity_test.py`, `graph_test.py`, `star_test.py` | finite exhaustive checks; each prints its case counts |
| `palm_local_checks.py` | `PASS combined local inequalities on all 32768 six-position graphs` |
| `palm_036_checks.py` | `PASS dilute matching lower sum ... > 1/9` (after `PASS 32768 six-position link graphs, all local weight boxes`) |
| `palm_036_certificate.cpp` | `PASS 2512488 leaves. Minimum leaf bound 225000000152 / 3000000000000.` |

Each program finishes in a few seconds on a laptop. The same files are the ancillary files (`anc/`) of the arXiv submission.

## Lean formalization

Lean 4 `v4.36.0`, with Mathlib pinned through `lake-manifest.json`.

```bash
cd lean
lake exe cache get   # optional: download prebuilt Mathlib
lake build
```

[`lean/README.md`](lean/README.md) maps each result of the paper to its Lean statement. The main entry points are
`Final.lean: theorem_1_1_finite` (every `r`), `MergeFinal.lean: theorem_1_1_finite_triples_full` and
`triple_constant_full` (triples, `ε₃ = 0.04248`), `theorem_8_1_full`, and `S8Dilute.lean: cor_8_5_tendsto`,
`cor_8_5_liminf`. A full build from a prebuilt Mathlib takes a few minutes, most of it the kernel evaluation of the
Section 7 certificate (`S7Kernel*.lean`). Not formalized: Section 8 (the constant `40/111`), Theorems 9.7 and 9.9 and the examples of Section 9, the unused bound
(6.3), the remark on thinning to a linear system, Proposition 10.2, Corollary 10.3, and the limit `n → ∞`. The Lean
names `theorem_8_1_full` and `cor_8_5_*` refer to Theorem 9.1 and Corollary 9.5 of the current paper.

## Citation

If you use this code, please cite the paper:

```bibtex
@misc{woo2026turan,
  author        = {Jae Oh Woo},
  title         = {Improving de Caen's Bound for Tur\'an Systems via Poisson Insertion},
  year          = {2026},
  eprint        = {2612.38780},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  doi           = {10.48550/arXiv.2612.38780},
  url           = {https://arxiv.org/abs/2612.38780}
}
```

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
