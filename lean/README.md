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
| Corollary 10.1 from the main inequality (pattern of a hypergraph, `A ≤ a`, `p = (r! e + n^r - (n)_r)/n^r`) | `Finite.lean: corollary_9_1` |
| **Theorem 1.1 in finite form** for every `r ≥ 3` | `Final.lean: theorem_1_1_finite` |

`theorem_1_1_finite`: for `2 ≤ ℓ ≤ a`, `0 < n`, an `(ℓ+1)`-uniform `H` on `Fin n` in which every
`(a+1)`-set contains an edge satisfies
`|H| ≥ n^r/r! · (ℓ!/((1 - ε_r) a^ℓ) - 1 + (n)_r/n^r)`, `ε_r = ((4r)^{-6})^ℓ/(8 ℓ!)`.

## Sections 5–7 and 9: the constant for triples and the conditional results (`ℓ = 2`)

Section numbers refer to the full version of the paper on arXiv. In the 30-page journal version, Section 7 is condensed into Proposition 7.1, which combines Lemma 7.1, §7.2 and §7.3 below; all other numbers agree. The Lean file prefixes `S5`–`S8` and the names `thm_8_1`,
`cor_8_5_*` follow an earlier numbering in which the conditional results formed Section 8; they now form
Section 9. Section 8 of the paper (thinned matchings, stars and wedges, `ε₃ = 3/40`), Theorem 9.7 (the
capped moment `Λ₂`) and Theorem 9.9 (the rate up to the critical activity) are not formalized; they are certified by `certificates/palm_036_certificate.cpp`,
`certificates/palm_036_checks.py` and `certificates/palm_local_checks.py`.

All of Sections 5–7 and 9 are formalized, with the cross-section inputs discharged in `Merge*.lean`.
The final statements, in namespace `Papers.turan_poisson_insertion.Merge`, are:

* `triple_constant_full`: every regular triple pattern satisfies `2/(1-0.04248) ≤ A² p`,
  i.e. `A²p/6 ≥ 12500/35907` (`triple_constant_full'`).
* `theorem_1_1_finite_triples_full`: for `2 ≤ a`, `0 < n`, a 3-uniform `H` on `Fin n` in which
  every `(a+1)`-set contains an edge satisfies
  `|H| ≥ n³/3! · (2/((1-0.04248) a²) - 1 + (n)_3/n³)`.
* `theorem_8_1_full`: Theorem 9.1 (`Λ ≤ 10⁻⁴` or `E* exp(-½e^{-1/8}k) ≤ 0.694` gives `A²p/6 > 0.4`).
* `S8.cor_8_5_tendsto`, `S8.cor_8_5_liminf`: Corollary 9.5 (dilute limit `w → w_t` for
  `0 < t < √e`, uniqueness of `w_t`, and `liminf A²p/6 ≥ 1/(6(1-e^{-1/2})) > 0.4235`).

| Paper | Lean |
|---|---|
| Lemma 5.1 (Harris, conditioning) | `S5Harris.lean: harris`, `harris_cond` |
| Lemma 5.2 (1)–(3), `w ≥ w₀`, products | `S5Triple.lean: void_one`, `void_two`, `void_three`, `w_ge_w0`, `void_prod` |
| (5.1) `Z_ab ≤ e^{-t w₀ k}` | `Zab_le` |
| (5.2) initial estimate | `initial_estimate`, `initial_estimate_0281` |
| ψ, λ_d, (5.3), (5.4), Lemma 5.3, Ξ bounds | `S5Psi.lean: psi2_le`, `first_moment`, `lam_third`, `lemma_5_3`, `Xi_le` |
| Lemma 5.4 (5.5), κ = 46/5 | `S5Match.lean: lemma_5_4` (marks replaced by Poisson splitting, `S5Split.lean`; stopping rule `S5Pivot.lean`) |
| §6 opening: V_res decomposition, Cauchy–Schwarz | `S6Resid.lean: vres_isLeast_affine`, `vres_decomp`, `vres_quadratic`, `vres_ge_cs` |
| Lemma 6.1 (6.1), `E S = E[NS] = 0` | `S6Adjoint.lean: adjoint_identity`, `expect_Sstat`, `expect_len_Sstat` |
| Lemma 6.1 (6.2) | `S6Norm.lean: norm_bound` |
| (6.4) for every link graph | `S6Graph.lean: pointwise_graph`, `S6Bridge.lean: pointwise_count` |
| Corollary 6.2 | `S6Trade.lean: trade`; F′ event bound `MergeEv.lean: ev_bound` |
| tangent inequality (7.1), Lemma 7.1 | `S7Palm.lean: tangent_ineq`, `S7Assembled.lean: lemma_7_1` |
| §7.2 reduction and case analysis | `S7Final.lean: reduction_7_2`, `S7Score.lean: score_gt` |
| §7.3 / App. A.1 certificate (`star_cert.py`) | checker `S7Cert.lean`, soundness `S7CertSound.lean`, `S7Cases.lean`, kernel evaluation `S7KernelA/I/J.lean` (`decide +kernel`) |
| Theorem 9.1, second condition | `S8Second.lean` |
| Lemma 9.2, path process, Lemma 9.3 (as used), (9.1), (9.2) | `S8Lemma82.lean: lemma_8_2`, `S8Avg.lean`, `S8Closed.lean`, `S8Qcoin.lean: Ex_Bnd_le`, `S8Two.lean: eq_two`, `Ex_Ep_iter` |
| Theorem 9.1, first condition (numerics of `coupling_cert.py`) | `S8First.lean: thm_8_1_first` |
| Corollary 9.5 | `S8Dilute.lean` |
| agreement of the separately defined objects | `MergeBridge.lean` |

Formalization choices in Sections 5–7 and 9:

* The product Poisson law of Lemmas 5.1–5.2 is the truncated product law on the box `{0,1,2}^X`,
  which contains all feasible triple lists; conditioning on feasibility gives exactly the Gibbs
  law. Harris's inequality is derived from Mathlib's `fkg`.
* The uniform marks of Lemma 5.4 are replaced by splitting each Poisson count into a prefix of
  mean `u·zx` and a rest of mean `(1-u)·zx`; the moments `E u* = 4/5`, `E u*² = 2/3` appear
  through the derivative in `u`.
* In the assembled lower bound (`lemma_7_1`) the integrals `I_i, J_i` run over `[s, T]` for a finite
  `T ≥ t_η`; the certificate uses `T = 5/2`, so no tail bound beyond `5/2` is needed. The certified rational
  data are rounded in the safe direction (`I̲` down, `J̄` up, to 10⁻¹⁵) and each rounding is checked
  in the kernel. The kernel evaluation takes a few minutes. `tools_s7/` holds the Python scripts
  that generated the literal data; they are not trusted, since every datum is rechecked in Lean.
* Lemma 9.3 is used through the bounds the proof needs (Hilbert–Schmidt norms, Cauchy–Schwarz,
  contraction), and the path process is encoded by averaging operators to finite depth.
* Not formalized: (6.3), which the paper does not use; Example 9.4 and the remark on thinning to a
  linear system; Proposition 10.2, Corollary 10.3, and the passage from the finite statements to the
  limit `t(a+1,r)`.
