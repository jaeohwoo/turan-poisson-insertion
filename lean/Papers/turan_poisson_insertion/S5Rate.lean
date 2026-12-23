/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Events

/-!
# The rate of first times (proof of Lemma 5.4, insertion step)

Let `F(m) = ∫ 1[Ad r m] dr` (`Fad`). Raising the threshold `u` of the split list inserts a
position into the prefix (`hasDerivAt_numP`); at such an insertion the stopping rule counts
the first time at which the `W^{≤d}`-link of a fresh root contains two disjoint edges
(`pivot`). Inserting the three earlier positions by (3.2) and bounding the counting event by
`good_prob` gives the rate

`∂ᵤ E[F(prefix)] ≥ u³ (t⁴/2) ∫ exp(-(4+u²)t²/2 - t(Ξ_o + u Ξ_v)) dν'`.

Main result:
* `rate_ge`: the unnormalized form of this inequality.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The lower bound `exp(-(4+u²)t²/2 - t(Ξ_o + u Ξ_v))` of the counting event. -/
@[expose] noncomputable def Qf (W : (X → ℕ) → Prop) (x : X → ℝ) (h t u : ℝ) (r a b c e : X) :
    ℝ :=
  exp (-((4 + u ^ 2) * t ^ 2 / 2 + t * (Xio W x h a b c e + u * Xiv W x h r a b c e)))

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h d : ℝ}

/-! ### Triples of labels -/

omit [Fintype X] in
theorem cnt3 (b c e : X) : cnt ![b, c, e] = unit b + unit c + unit e := by
  funext i
  simp only [cnt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Pi.add_apply, unit, Pi.single_apply, @eq_comm _ i]
  rfl

omit [DecidableEq X] in
theorem sum_fin3 (f : (Fin 3 → X) → ℝ) : ∑ y, f y = ∑ b, ∑ c, ∑ e, f ![b, c, e] := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_unique]
  congr 1

/-! ### Pair-space bookkeeping -/

omit [DecidableEq X] in
theorem descProd_liftL (M : X ⊕ X → ℕ) (c : X → ℕ) :
    descProd M (liftL c) = descProd (lowP M) c := by
  unfold descProd
  rw [Fintype.prod_sum_type]
  simp [liftL, lowP]

omit [DecidableEq X] in
theorem prod_ubar_liftL {z u : ℝ} (c : X → ℕ) :
    ∏ i, ubar x z u i ^ liftL c i = (u * z) ^ len c * ∏ k, x k ^ c k := by
  rw [Fintype.prod_sum_type]
  simp only [liftL, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, mul_one, ubar]
  unfold len
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_pow]
  ring_nf

omit [Fintype X] [DecidableEq X] in
theorem mergeP_sub_liftL {M : X ⊕ X → ℕ} {c : X → ℕ} (hc : c ≤ lowP M) (e : X → ℕ) :
    mergeP (M - liftL c) + (c + e) = mergeP M + e := by
  funext l
  have := hc l
  simp only [mergeP, lowP, liftL, Pi.add_apply, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply] at this ⊢
  omega

/-! ### Symmetry of the integrand of `ν'` -/

theorem indR_Wle_comm (r a b : X) : indR (Wle W x h d r a b) = indR (Wle W x h d r b a) := by
  rw [Wle_swap23]

theorem Npm_swap_bc (r a b c e : X) :
    Npm W x h d r a c b e = Npm W x h d r a b c e := by
  unfold Npm; rw [indR_Wle_comm r c b]; ring

theorem Npm_swap_be (r a b c e : X) :
    Npm W x h d r a e c b = Npm W x h d r a b c e := by
  unfold Npm; rw [indR_Wle_comm r c b, indR_Wle_comm r e b, indR_Wle_comm r e c]; ring

omit [Fintype X] in
theorem noTri_swap_bc (a b c e : X) : NoTri W a c b e ↔ NoTri W a b c e := by
  unfold NoTri
  rw [show unit a + unit c + unit b = unit a + unit b + unit c by abel,
    show unit c + unit b + unit e = unit b + unit c + unit e by abel]
  tauto

omit [Fintype X] in
theorem noTri_swap_be (a b c e : X) : NoTri W a e c b ↔ NoTri W a b c e := by
  unfold NoTri
  rw [show unit a + unit e + unit c = unit a + unit c + unit e by abel,
    show unit a + unit e + unit b = unit a + unit b + unit e by abel,
    show unit a + unit c + unit b = unit a + unit b + unit c by abel,
    show unit e + unit c + unit b = unit b + unit c + unit e by abel]
  tauto

theorem Qf_swap_bc (t u : ℝ) (r a b c e : X) :
    Qf W x h t u r a c b e = Qf W x h t u r a b c e := by
  unfold Qf Xio Xiv
  rw [kn_comm c b]
  ring_nf

theorem Qf_swap_be (t u : ℝ) (r a b c e : X) :
    Qf W x h t u r a e c b = Qf W x h t u r a b c e := by
  unfold Qf Xio Xiv
  rw [kn_comm c b, kn_comm e b, kn_comm e c]
  ring_nf

/-- **Symmetrization**: counting the three matchings of `a, b, c, e` against `1/N_pm` gives
`∫ 1[NoTri] 1[N_pm > 0] Q = 3 p² ν'(Q)`. -/
theorem sym_sum (hp : 0 < pmass 2 W x) (t u : ℝ) :
    ∑ r, ∑ a, ∑ b, ∑ c, ∑ e, x r * x a * x b * x c * x e *
        (indR (NoTri W a b c e) * (Npm W x h d r a b c e / Npm W x h d r a b c e) *
          Qf W x h t u r a b c e)
      = 3 * pmass 2 W x ^ 2 *
        nuI W x h d (fun r a b c e => wM W x h d r a b c e * Qf W x h t u r a b c e) := by
  set E := fun r a b => indR (Wle W x h d r a b)
  set G := fun r a b c e => x r * x a * x b * x c * x e *
    (indR (NoTri W a b c e) / Npm W x h d r a b c e * Qf W x h t u r a b c e)
  have hG_bc : ∀ r a b c e, G r a c b e = G r a b c e := by
    intro r a b c e
    simp only [G, Npm_swap_bc, Qf_swap_bc, noTri_swap_bc]
    ring
  have hG_be : ∀ r a b c e, G r a e c b = G r a b c e := by
    intro r a b c e
    simp only [G, Npm_swap_be, Qf_swap_be, noTri_swap_be]
    ring
  have hsplit : ∀ r a b c e, x r * x a * x b * x c * x e *
      (indR (NoTri W a b c e) * (Npm W x h d r a b c e / Npm W x h d r a b c e) *
        Qf W x h t u r a b c e)
      = E r a b * E r c e * G r a b c e + E r a c * E r b e * G r a b c e
        + E r a e * E r b c * G r a b c e := by
    intro r a b c e
    simp only [E, G]
    unfold Npm
    ring
  simp only [hsplit, Finset.sum_add_distrib]
  -- the second and third matchings are the first after relabelling
  have h2 : ∑ r, ∑ a, ∑ b, ∑ c, ∑ e, E r a c * E r b e * G r a b c e
      = ∑ r, ∑ a, ∑ b, ∑ c, ∑ e, E r a b * E r c e * G r a b c e := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => ?_
    rw [← hG_bc r a c b e]
  have h3 : ∑ r, ∑ a, ∑ b, ∑ c, ∑ e, E r a e * E r b c * G r a b c e
      = ∑ r, ∑ a, ∑ b, ∑ c, ∑ e, E r a b * E r c e * G r a b c e := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    rw [sum3_swap13]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => ?_
    rw [← hG_be r a e c b]
    simp only [E]
    rw [indR_Wle_comm r e c]
  rw [h2, h3]
  have h3A : ∀ A : ℝ, A + A + A = 3 * A := fun A => by ring
  rw [h3A, mul_assoc]
  congr 1
  unfold nuI
  have hp2 : pmass 2 W x ^ 2 ≠ 0 := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [E, G, psi, wM]
  field_simp

/-! ### The rate -/

section rate

variable (hdiag : ∀ i, W (Pi.single i 3)) (hx0 : ∀ i, 0 ≤ x i) (hreg : Regular 2 W x)
  (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) {t : ℝ} (ht : 0 < t)

omit [Fintype X] in
theorem sum_mul_expect {I : Type*} [Fintype I] {S : Finset (I → ℕ)} {v : I → ℝ}
    (hZ : partition S v 1 ≠ 0) (f : (I → ℕ) → ℝ) :
    ∑ M ∈ S, wt 1 v M * f M = partition S v 1 * expect S v 1 f := by
  unfold expect; field_simp

include hdiag hx0 hreg hh hhp ht in
/-- The insertion of the three earlier positions, for fixed labels. -/
theorem insert_three {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (k r : X) (y : Fin 3 → X)
    (hΘ : Theta W x h d r k (cnt y) ≠ 0) :
    (u * (t / h)) ^ 3 * (∏ i, x (y i)) * Qf W x h t u r k (y 0) (y 1) (y 2)
      ≤ expect (S2 W) (ubar x (t / h) u) 1 (fun M =>
        indR (mergeP M + unit k ∈ lists 2 W) * ((descProd (lowP M) (cnt y) : ℝ) *
          indR (Vst W x h d r (lowP M - cnt y) (cnt y + unit k)))) := by
  set z := t / h
  have hz : 0 ≤ z := div_nonneg ht.le hh.le
  have hub := ubar_nonneg hx0 hz hu0.le hu1.le
  set c := cnt y
  set G : (X ⊕ X → ℕ) → ℝ := fun M => indR (mergeP M + (c + unit k) ∈ lists 2 W) *
    indR (Vst W x h d r (lowP M) (c + unit k))
  have hS : ∀ n D, n + D ∈ S2 W → n ∈ S2 W := fun n D hn => S2_down_add hdiag n D hn
  have hins := expect_descProd (S := S2 W) (x := ubar x z u) hS 1 (liftL c) G
  have hL : expect (S2 W) (ubar x z u) 1 (fun M =>
        indR (mergeP M + unit k ∈ lists 2 W) * ((descProd (lowP M) c : ℝ) *
          indR (Vst W x h d r (lowP M - c) (c + unit k))))
      = expect (S2 W) (ubar x z u) 1
        (fun n => (descProd n (liftL c) : ℝ) * G (n - liftL c)) := by
    refine expect_congr fun M _ => ?_
    rw [descProd_liftL]
    by_cases hc : c ≤ lowP M
    · simp only [G, mergeP_sub_liftL hc]
      rw [show lowP (M - liftL c) = lowP M - c from rfl]
      ring
    · rw [descProd_eq_zero hc]; simp
  have hlen : len c = 3 := len_cnt y
  rw [hL, hins, one_pow, one_mul, prod_ubar_liftL, hlen, prod_pow_cnt]
  have hc' : c + unit k = unit k + unit (y 0) + unit (y 1) + unit (y 2) := by
    have : c = cnt ![y 0, y 1, y 2] := by
      congr 1
    rw [this, cnt3]; abel
  have hT : NoTriC W (unit k + unit (y 0) + unit (y 1) + unit (y 2)) := by
    rw [← hc']; exact (indR_ne_zero hΘ).2
  have hgood := good_prob (d := d) hdiag hx0 hreg hh hhp ht.le hu0.le hu1.le r k (y 0) (y 1)
    (y 2) hT
  rw [← hc'] at hgood
  have hmono : expect (S2 W) (ubar x z u) 1 (fun M =>
        indR (mergeP M + (c + unit k) ∈ lists 2 W ∧ Vst W x h d r (lowP M) (c + unit k)))
      ≤ expect (S2 W) (ubar x z u) 1 (fun n => if n + liftL c ∈ S2 W then G n else 0) := by
    refine expect_mono zero_le_one hub (partition_pos _ _ zero_le_one hub (zero_mem_S2 hdiag))
      fun M _ => ?_
    by_cases hA : mergeP M + (c + unit k) ∈ lists 2 W ∧ Vst W x h d r (lowP M) (c + unit k)
    · have hmem : M + liftL c ∈ S2 W := by
        rw [mem_S2, mergeP_add, mergeP_liftL]
        refine lists_le hdiag hA.1 fun l => ?_
        simp only [Pi.add_apply]; omega
      simp only [hmem, ite_true, G]
      rw [indR_of hA, indR_of hA.1, indR_of hA.2, one_mul]
    · rw [indR_of_not hA]
      split_ifs
      · exact mul_nonneg (indR_nonneg _) (indR_nonneg _)
      · exact le_rfl
  have hpos : 0 ≤ (u * z) ^ 3 * ∏ i, x (y i) :=
    mul_nonneg (pow_nonneg (mul_nonneg hu0.le hz) _) (Finset.prod_nonneg fun i _ => hx0 _)
  calc (u * z) ^ 3 * (∏ i, x (y i)) * Qf W x h t u r k (y 0) (y 1) (y 2)
      ≤ (u * z) ^ 3 * (∏ i, x (y i)) * expect (S2 W) (ubar x z u) 1 (fun M =>
        indR (mergeP M + (c + unit k) ∈ lists 2 W ∧ Vst W x h d r (lowP M) (c + unit k))) :=
        mul_le_mul_of_nonneg_left hgood hpos
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hpos

/-- `Θ ≥ 1[NoTri] 1[N_pm > 0]`. -/
theorem theta_ge (r k b c e : X) :
    indR (NoTri W k b c e) * (Npm W x h d r k b c e / Npm W x h d r k b c e)
      ≤ Theta W x h d r k (cnt ![b, c, e]) := by
  by_cases hN : Npm W x h d r k b c e = 0
  · rw [hN, div_zero, mul_zero]; exact indR_nonneg _
  · rw [div_self hN, mul_one]
    refine indR_mono fun hT => ?_
    rw [cnt3]
    have hv : unit b + unit c + unit e + unit k = unit k + unit b + unit c + unit e := by abel
    rw [hv]
    refine ⟨?_, noTriC_of_noTri hT⟩
    unfold Npm at hN
    by_cases h1 : Wle W x h d r k b ∧ Wle W x h d r c e
    · exact ⟨k, b, c, e, rfl, h1.1, h1.2⟩
    by_cases h2 : Wle W x h d r k c ∧ Wle W x h d r b e
    · exact ⟨k, c, b, e, by abel, h2.1, h2.2⟩
    by_cases h3 : Wle W x h d r k e ∧ Wle W x h d r b c
    · exact ⟨k, e, b, c, by abel, h3.1, h3.2⟩
    exfalso
    apply hN
    rw [← indR_and, ← indR_and, ← indR_and, indR_of_not h1, indR_of_not h2, indR_of_not h3]
    ring

include hdiag hx0 hreg hh hhp ht in
/-- **The rate of first times**: for `0 < u < 1`,
`z E[∑ₖ xₖ 1(feasible) (F(low + eₖ) - F(low))] ≥ u³ (t⁴/2) ν'(Q_u)` (unnormalized by the
total mass `Z` of the Gibbs list). -/
theorem rate_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    partition (lists 2 W) x (t / h) * u ^ 3 * (t ^ 4 / 2) *
        nuI W x h d (fun r a b c e => wM W x h d r a b c e * Qf W x h t u r a b c e)
      ≤ t / h * ∑ M ∈ S2 W, wt 1 (ubar x (t / h) u) M * ∑ k, x k *
        (indR (mergeP M + unit k ∈ lists 2 W) *
          (Fad W x h d (lowP M + unit k) - Fad W x h d (lowP M))) := by
  set z := t / h
  have hz : 0 < z := div_pos ht hh
  have hub := ubar_nonneg hx0 hz.le hu0.le hu1.le
  have hp := pmass_pos' hh hhp
  have hZ := partP_eq (x := x) (z := z) hdiag hu0.le hu1.le
  have hZpos : 0 < partition (S2 W) (ubar x z u) 1 :=
    partition_pos _ _ zero_le_one hub (zero_mem_S2 hdiag)
  set H : X → X → (Fin 3 → X) → (X ⊕ X → ℕ) → ℝ := fun k r y M =>
    indR (mergeP M + unit k ∈ lists 2 W) * ((descProd (lowP M) (cnt y) : ℝ) *
      indR (Vst W x h d r (lowP M - cnt y) (cnt y + unit k)))
  -- pointwise: the pivot
  have hpt : ∀ M ∈ S2 W, ∑ k, ∑ r, ∑ y : Fin 3 → X,
        x k * x r * (Theta W x h d r k (cnt y) / 6) * H k r y M
      ≤ ∑ k, x k * (indR (mergeP M + unit k ∈ lists 2 W) *
          (Fad W x h d (lowP M + unit k) - Fad W x h d (lowP M))) := by
    intro M _
    refine Finset.sum_le_sum fun k _ => ?_
    have hF : Fad W x h d (lowP M + unit k) - Fad W x h d (lowP M)
        = ∑ r, x r * (indR (Ad W x h d r (lowP M + unit k)) - indR (Ad W x h d r (lowP M))) := by
      unfold Fad; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_; ring
    rw [hF]
    have hI := indR_nonneg (mergeP M + unit k ∈ lists 2 W)
    calc ∑ r, ∑ y : Fin 3 → X, x k * x r * (Theta W x h d r k (cnt y) / 6) * H k r y M
        = x k * (indR (mergeP M + unit k ∈ lists 2 W) * ∑ r, x r * ∑ y : Fin 3 → X,
            (descProd (lowP M) (cnt y) : ℝ) * (Theta W x h d r k (cnt y) / 6) *
              indR (Vst W x h d r (lowP M - cnt y) (cnt y + unit k))) := by
          simp only [Finset.mul_sum, H]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (pivot r k (lowP M))
              (hx0 r)) hI) (hx0 k)
  -- the expectation of the pivot sum
  have hexp : ∀ k r (y : Fin 3 → X),
      x k * x r * (Theta W x h d r k (cnt y) / 6) *
          ((u * z) ^ 3 * (∏ i, x (y i)) * Qf W x h t u r k (y 0) (y 1) (y 2))
        ≤ x k * x r * (Theta W x h d r k (cnt y) / 6) *
          expect (S2 W) (ubar x z u) 1 (H k r y) := by
    intro k r y
    by_cases hΘ : Theta W x h d r k (cnt y) = 0
    · rw [hΘ]; simp
    · have h0 : 0 ≤ x k * x r * (Theta W x h d r k (cnt y) / 6) :=
        mul_nonneg (mul_nonneg (hx0 k) (hx0 r)) (div_nonneg (indR_nonneg _) (by norm_num))
      exact mul_le_mul_of_nonneg_left
        (insert_three hdiag hx0 hreg hh hhp ht hu0 hu1 k r y hΘ) h0
  have hE : expect (S2 W) (ubar x z u) 1 (fun M => ∑ k, ∑ r, ∑ y : Fin 3 → X,
        x k * x r * (Theta W x h d r k (cnt y) / 6) * H k r y M)
      = ∑ k, ∑ r, ∑ y : Fin 3 → X, x k * x r * (Theta W x h d r k (cnt y) / 6) *
        expect (S2 W) (ubar x z u) 1 (H k r y) := by
    rw [expect_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expect_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [expect_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [expect_mul_left]
  -- assemble
  have hmain : ∑ k, ∑ r, ∑ y : Fin 3 → X, x k * x r * (Theta W x h d r k (cnt y) / 6) *
        ((u * z) ^ 3 * (∏ i, x (y i)) * Qf W x h t u r k (y 0) (y 1) (y 2))
      ≤ expect (S2 W) (ubar x z u) 1 (fun M => ∑ k, x k *
        (indR (mergeP M + unit k ∈ lists 2 W) *
          (Fad W x h d (lowP M + unit k) - Fad W x h d (lowP M)))) :=
    calc _ ≤ ∑ k, ∑ r, ∑ y : Fin 3 → X, x k * x r * (Theta W x h d r k (cnt y) / 6) *
            expect (S2 W) (ubar x z u) 1 (H k r y) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ =>
            Finset.sum_le_sum fun y _ => hexp k r y
      _ = _ := hE.symm
      _ ≤ _ := expect_mono zero_le_one hub hZpos hpt
  -- the left side in `ν'` form
  have hQ0 : ∀ r a b c e, 0 ≤ Qf W x h t u r a b c e := fun _ _ _ _ _ => (exp_pos _).le
  have hleft : (u * z) ^ 3 / 6 * (3 * pmass 2 W x ^ 2 *
        nuI W x h d (fun r a b c e => wM W x h d r a b c e * Qf W x h t u r a b c e))
      ≤ ∑ k, ∑ r, ∑ y : Fin 3 → X, x k * x r * (Theta W x h d r k (cnt y) / 6) *
        ((u * z) ^ 3 * (∏ i, x (y i)) * Qf W x h t u r k (y 0) (y 1) (y 2)) := by
    rw [← sym_sum hp t u, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sum_fin3, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hth := theta_ge (W := W) (x := x) (h := h) (d := d) r k b c e
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hw : 0 ≤ (u * z) ^ 3 / 6 * (x r * x k * x b * x c * x e) *
        Qf W x h t u r k b c e := by
      have := hx0 r; have := hx0 k; have := hx0 b; have := hx0 c; have := hx0 e
      have : 0 ≤ u * z := mul_nonneg hu0.le hz.le
      have := hQ0 r k b c e
      positivity
    have := mul_le_mul_of_nonneg_left hth hw
    calc _ = (u * z) ^ 3 / 6 * (x r * x k * x b * x c * x e) * Qf W x h t u r k b c e *
          (indR (NoTri W k b c e) * (Npm W x h d r k b c e / Npm W x h d r k b c e)) := by ring
      _ ≤ (u * z) ^ 3 / 6 * (x r * x k * x b * x c * x e) * Qf W x h t u r k b c e *
          Theta W x h d r k (cnt ![b, c, e]) := this
      _ = _ := by ring
  have hz4 : z ^ 4 * pmass 2 W x ^ 2 = t ^ 4 := by
    rw [← hhp]; simp only [z]; field_simp
  rw [sum_mul_expect hZpos.ne', hZ]
  have hZL : 0 ≤ partition (lists 2 W) x z :=
    (partition_pos _ _ hz.le hx0 (zero_mem_lists hdiag)).le
  calc partition (lists 2 W) x z * u ^ 3 * (t ^ 4 / 2) *
        nuI W x h d (fun r a b c e => wM W x h d r a b c e * Qf W x h t u r a b c e)
      = z * partition (lists 2 W) x z * ((u * z) ^ 3 / 6 * (3 * pmass 2 W x ^ 2 *
        nuI W x h d (fun r a b c e => wM W x h d r a b c e * Qf W x h t u r a b c e))) := by
        rw [← hz4]; ring
    _ ≤ z * partition (lists 2 W) x z * expect (S2 W) (ubar x z u) 1 (fun M => ∑ k, x k *
        (indR (mergeP M + unit k ∈ lists 2 W) *
          (Fad W x h d (lowP M + unit k) - Fad W x h d (lowP M)))) :=
        mul_le_mul_of_nonneg_left (hleft.trans hmain) (mul_nonneg hz.le hZL)
    _ = _ := by ring

end rate

end

end Papers.turan_poisson_insertion
