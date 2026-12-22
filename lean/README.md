# Lean formalization of "Improving de Caen's bound for Turán systems via Poisson insertion"

Build: `lake build` (Lean 4.36.0, Mathlib via PaperLib).
No `sorry`, no new axioms; `#print axioms` on every main theorem reports only
`propext`, `Classical.choice`, `Quot.sound`.

## Model

* Labels: a finite type `X`. Law `x : X → ℝ` with `x i > 0` and `∑ x = 1`.
* A list is its count vector `n : X → ℕ`; its sets of `r = ℓ + 1` distinct positions are the
  count vectors `m ≤ n` with `len m = ℓ + 1`. A symmetric pattern `W : X^r → {0,1}` is a
  predicate on such count vectors; the diagonal condition is `W (Pi.single i (ℓ+1))`.
* `p = ∫ W dx^{⊗r}` and regularity `∫ W(a,b) dx^{⊗ℓ}(b) = p` are stated as sums over tuples
  `Fin r → X` (`pmass`, `Regular`), exactly as integrals against `x^{⊗r}`.
* `h > 0` with `h^ℓ = p`, `z = t/h`.

## Paper → Lean

| Paper | Lean (`Papers/turan_poisson_insertion/`) |
|---|---|
| Lemma 3.1 (insertion identity) | `Insertion.lean: insertion_identity`, `Gibbs.lean: expect_insertion` |
| `d/d log z E f = Cov(N,f)` | `Gibbs.lean: hasDerivAt_expect` |
| `E N = z w`, `Var N = z(w-u) > 0` | `expect_len`, `var_len_eq`, `w_sub_u_pos` |
| deletion count, `P_del = u + z Var U` | `deletion_count`, `pdel_eq` |
| regression, (3.4) `P_del = uw/(w-u) + z V_res` | `vres_isLeast`, `pdel_eq_vres` |
| repair deficit `Δ ≥ ℓ D ≥ 0` | `Pattern.lean: repair_deficit_pointwise`, `Lemma32.lean: delta_ge_D` |
| `w - u ≥ w^{ℓ+1}` | `w_sub_u_ge_pow` |
| (3.3) `-tR' = ℓ!(w-u)/(t^ℓ w^{ℓ+1})(Δ + zV_res) ≥ ℓ!ℓD/t^ℓ` | `lemma_3_2` |
| `R(0+) = 1` | `Endpoints.lean: tendsto_RF_zero` |
| `R(∞) = ℓ!/(A^ℓ p)` | `tendsto_RF_atTop` |
| (3.5) integrated inequality | `integral_inequality` |
| multinomial link between tuple integrals and count vectors | `bridge` |

`Flow.lean` holds the scalar algebra (regression minimum, (3.4) algebra, Bernoulli step,
logarithmic derivative of `R`).

## Section 4: the quantitative gap for every fixed uniformity

The main result is `Main.lean: main_theorem`. For `ℓ ≥ 2`, every pattern satisfying the
diagonal condition, every positive law `x` with `∑ x = 1`, and regularity, it proves
`ℓ! / (1 - ε_r) ≤ A^ℓ p` with `ε_r = ((4(ℓ+1))^{-6})^ℓ / (8 ℓ!)`. The parameter `h = p^{1/ℓ}` is
built inside the proof, and `pmass_pos` shows `p > 0`.

| Paper | Lean (`Papers/turan_poisson_insertion/`) |
|---|---|
| (3.2) iterated insertion | `Iterated.lean: iterated_insertion`, `expect_descProd` |
| `Z_t(c)`, `L(t)`, failure of `k` coordinates | `Loss.lean: ZF`, `LF`, `LFk` |
| (3.6) first inequality `q ≤ t^ℓ/ℓ! (1 - L)` | `one_sub_wF_le` |
| `R ≤ 1`, `R` nonincreasing | `RF_le_one`, `RF_antitoneOn` |
| (3.6) second inequality `1 - R ≥ L - ℓ t^ℓ/ℓ!` | `one_sub_RF_ge` |
| `P(j coordinates fail) ≤ L` for `j ≤ ℓ` | `LFk_le` |
| (4.1) `s_r`, `d_j`, `ε_r`; heavy, light | `Assembly.lean: sr`, `qr`, `epsr`, `Kc`, `Heavy`, `Light` |
| §4.3 assembly | `assembly` |
| Lemma 4.1 | `Heavy.lean: lemma_4_1` |
| maximal heavy subset, pigeonhole `α ≥ 1/(4r^{j+1})` | `exists_maxHeavy`, `exists_alpha` |
| (4.4) | `partial_bound` |
| `E Y`, second moment `E[Y² ∣ y]` | `expect_Tn`, `expect_Tn_sq_le` (`inner_empty`, `inner_ne`) |
| Cauchy–Schwarz step, `L ≥ α d_j t^m / (12 m!)` | `M_le`, `alpha_ineq`, `final_num` |
| Lemma 4.2 | `Light.lean: lemma_4_2` |
| event `E` and its consequences | `LightComb.lean: Good`, `good_feasible`, `good_disjoint`, `good_link` |
| multiplicity `2(ℓ!)²` | `sum_pairs_le` |
| (4.6) mixed estimate | `LightMixed.lean: Psi_le` (cases `Psi_le_inside`, `Psi_le_split`) |
| `ν(1) ≥ P*(light)² ≥ 9/16` | `N0_ge` |
| union bound over sets of marked positions | `Light.lean: expect_good_ge`, `two_fact_sq_DF_ge`, `union_sum_le` |
| Theorem for general `r` (§4.3) | `Main.lean: main_theorem` |

Formalization choices:

* (3.2) is stated in count form. The sum over ordered `j`-tuples of distinct positions of `n`
  with labels `y` is `descProd n (cnt y) = ∏_i (n_i)_{(cnt y)_i}` (`sum_descProd_cnt`).
* Lemma 4.1 does not use Cauchy–Schwarz. For each `c` it uses the pointwise inequality
  `T ≤ μ 1(T > 0) + T²/(4μ)` with `μ = z^m C K(c)`, where `C = 1 + 3m!/(d_j t^m)`. This gives
  `∫ F Z ≤ C K (1 - Z(c)) + K'/4`. Averaging over `c` gives `(3/4) α ≤ (C + 1) L`, which is
  enough because the final comparison has slack.
* In the second moment, the `i = m` identification is bounded by `m! F(y, b) ≤ m!`. Every
  `0 < i ≤ m` term is bounded by `(m)_i h^{m-i} ≤ m! h^{m-i}`, and together this gives
  `E T² ≤ z^m K' (z^m K' + m!(1+t)^m)` with `(1+t)^m ≤ e^{mt} < 3`.

## Reduction to regular patterns and the finite theorem

| Paper | Lean |
|---|---|
| Lemma 2.1, regularity (minimize `p` on the simplex, Lagrange, restrict to the support) | `Reduction.lean: reduction_regular` |
| Corollary 9.1 from the main inequality (pattern of a hypergraph, `A ≤ a`, `p = (r! e + n^r - (n)_r)/n^r`) | `Finite.lean: corollary_9_1` |
| **Theorem 1.1 in finite form** for every `r ≥ 3` | `Final.lean: theorem_1_1_finite` |

`theorem_1_1_finite`: for `2 ≤ ℓ ≤ a`, `0 < n`, an `(ℓ+1)`-uniform `H` on `Fin n` in which every
`(a+1)`-set contains an edge satisfies
`|H| ≥ n^r/r! · (ℓ!/((1 - ε_r) a^ℓ) - 1 + (n)_r/n^r)`, `ε_r = ((4r)^{-6})^ℓ/(8 ℓ!)`.

Not formalized: Sections 5–8 (the triple constant 12500/35907, its rational certificate, and
the conditional results), and the passage from the finite statement to the limit `t(a+1,r)`.
