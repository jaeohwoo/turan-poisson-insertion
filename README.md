# Improving de Caen's bound for Turán systems via Poisson insertion

Companion repository for the paper *Improving de Caen's bound for Turán systems via Poisson insertion* by Jae Oh Woo.

**Paper:** arXiv link coming soon <!-- TODO: replace with https://arxiv.org/abs/XXXX.XXXXX -->

It contains two independent checks of the paper:

| Folder | What it checks |
|---|---|
| [`certificates/`](certificates/) | Exact rational-arithmetic programs behind the computational steps, including the certified triple-system bound `t_*(3) ≥ 12500/35907 ≈ 0.34812`. |
| [`lean/`](lean/) | A Lean 4 formalization of Section 3 and of the general-`r` main theorem (Theorem 1.1, finite form). No `sorry`; only the standard axioms. |

## Certificates

The programs use only the Python standard library (Python 3.10 or later). Every decision is made in exact rational arithmetic (`fractions.Fraction`); floating point is used only for printing. The checks are `assert` statements, so **do not run with `-O`**.

```bash
cd certificates
for f in *.py; do python3 "$f"; done
```

| Program | Expected last line |
|---|---|
| `star_cert.py` | `bound 12500/35907 0.3481215361907149` |
| `coupling_cert.py` | `alpha lower, rho upper, error upper, w lower, bound lower: ...` |
| `scale_test.py` | `All scale inequalities passed for 3 <= r <= 100.` |
| `audit.py`, `cavity_test.py`, `graph_test.py`, `star_test.py` | finite exhaustive checks; each prints its case counts |

Each program finishes in a few seconds on a laptop. The same files are the ancillary files (`anc/`) of the arXiv submission.

## Lean formalization

Lean 4 `v4.36.0`, with Mathlib pinned through `lake-manifest.json`.

```bash
cd lean
lake exe cache get   # optional: download prebuilt Mathlib
lake build
```

[`lean/README.md`](lean/README.md) maps each result of the paper to its Lean statement. The main entry points are `Main.lean: main_theorem` and `Final.lean: theorem_1_1_finite`. Sections 5 to 8 of the paper (the triple-system constant and its certificate, and the conditional results) and the limit `n → ∞` are not formalized; the triple-system constant is checked by `certificates/star_cert.py` instead.

## Citation

If you use this code, please cite the paper:

```bibtex
@misc{woo2026turan,
  author = {Jae Oh Woo},
  title  = {Improving de Caen's bound for Tur\'an systems via Poisson insertion},
  year   = {2026},
  note   = {arXiv preprint, identifier to be added}
}
```

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
