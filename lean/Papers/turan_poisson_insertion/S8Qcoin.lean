/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Closed

/-!
# The bound (8.Qcoin)

`bnd` is the right side of the bound of Lemma 8.2 for `1 - Q`; `Bnd = Avg bnd` is its average
over one step. At depth `m`,

`E_m Bnd ≤ [m + (2m + 2) t] Λ`, `t = z h`,

which is (8.Qcoin), since `1 - Q ≤ bnd` pointwise (`one_sub_Qf_le`).
-/

namespace Papers.turan_poisson_insertion.S8

open Finset Set MeasureTheory

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ) (z : ℝ)

/-- The right side of the bound of Lemma 8.2 for `1 - Q`. -/
@[expose] noncomputable def bnd (ℋ : List (X × ℝ)) (c a b : X) (θ : ℝ) : ℝ :=
  (ℋ.map fun e => cl e.2 * Wt W e.1 a b).sum
    + z * (Kt W x a b + ((ℋ ++ [(c, θ)]).map fun e => cl e.2 * (Kt W x e.1 a + Kt W x e.1 b)).sum)

/-- Its average over one step. -/
@[expose] noncomputable def Bnd (c : X) (ℋ : List (X × ℝ)) : ℝ := Avg W x (bnd W x z ℋ c) c

/-- The history part `G₀ = B₂ + (2zK) P`. -/
@[expose] noncomputable def G0 (v c : X) : ℝ :=
  B2 W x v c + Gstep W x (fun v a => 2 * z * Kt W x v a) v c

/-- The label part `H₀`. -/
@[expose] noncomputable def H0 (c : X) : ℝ :=
  Hstep W x (fun a b => 2 * z * Kt W x a b) (fun _ => 0) c

variable {W x z}

theorem bnd_cont (ℋ : List (X × ℝ)) (c : X) : Cθ (bnd W x z ℋ c) := by
  intro a b
  unfold bnd
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  fun_prop

theorem Bnd_eq : Bnd W x z = Fcl (G0 W x z) (H0 W x z) := by
  funext c ℋ
  unfold Bnd
  have e : bnd W x z ℋ c = fun a b θ =>
      ((ℋ.map fun e => cl e.2 * (Wt W e.1 a b + z * (Kt W x e.1 a + Kt W x e.1 b))).sum
        + z * Kt W x a b) + cl θ * (z * (Kt W x c a + Kt W x c b)) := by
    funext a b θ
    unfold bnd
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    have : ∀ l : List (X × ℝ), (l.map fun e => cl e.2 * (Wt W e.1 a b
        + z * (Kt W x e.1 a + Kt W x e.1 b))).sum = (l.map fun e => cl e.2 * Wt W e.1 a b).sum
          + z * (l.map fun e => cl e.2 * (Kt W x e.1 a + Kt W x e.1 b)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [this]; ring
  rw [e, Avg_affine]
  set L : X → X → ℝ := fun a b =>
    (ℋ.map fun e => cl e.2 * (Wt W e.1 a b + z * (Kt W x e.1 a + Kt W x e.1 b))).sum with hL
  have hA : ∑ a, ∑ b, πc W x c a b * (L a b + z * Kt W x a b)
      = ∑ a, ∑ b, πc W x c a b * L a b + ∑ a, ∑ b, πc W x c a b * (z * Kt W x a b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hB : ∑ a, ∑ b, πc W x c a b * L a b = (ℋ.map fun e => cl e.2 * G0 W x z e.1 c).sum := by
    simp only [hL]
    rw [sum_sum_list]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    unfold G0 B2 Gstep
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hC : ∑ a, ∑ b, πc W x c a b * (z * Kt W x a b)
      + 1 / 2 * ∑ a, ∑ b, πc W x c a b * (z * (Kt W x c a + Kt W x c b)) = H0 W x z c := by
    unfold H0 Hstep
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  change ∑ a, ∑ b, πc W x c a b * (L a b + z * Kt W x a b)
      + 1 / 2 * ∑ a, ∑ b, πc W x c a b * (z * (Kt W x c a + Kt W x c b)) = _
  rw [hA, hB, add_assoc, hC]
  rfl

theorem Bnd_nice : Nice (Bnd W x z) := by
  rw [Bnd_eq]; exact Nice.fcl _ _

/-! ### Linearity of `G ↦ G P` and of `E2` -/

theorem Gstep_add (G₁ G₂ : X → X → ℝ) :
    Gstep W x (fun v c => G₁ v c + G₂ v c) = fun v c => Gstep W x G₁ v c + Gstep W x G₂ v c := by
  funext v c
  unfold Gstep
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem iter_Gstep_add (G₁ G₂ : X → X → ℝ) (j : ℕ) :
    (Gstep W x)^[j] (fun v c => G₁ v c + G₂ v c)
      = fun v c => (Gstep W x)^[j] G₁ v c + (Gstep W x)^[j] G₂ v c := by
  induction j generalizing G₁ G₂ with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Gstep_add, ih]

theorem E2_add (G₁ G₂ : X → X → ℝ) :
    E2 W x (fun a b => G₁ a b + G₂ a b) = E2 W x G₁ + E2 W x G₂ := by
  unfold E2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### The norms in terms of `Λ` -/

section norms

variable {h : ℝ} (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x) (hh : 0 < h)
  (hhp : h ^ 2 = pmass 2 W x)

include hp hh in
/-- `∫∫ K² = p h Λ`. -/
theorem sumK2 : ∑ a, ∑ b, x a * x b * Kt W x a b ^ 2 = pmass 2 W x * h * Lam W x h := by
  unfold Lam Estar kt
  have e : ∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c * (Kt W x a b / h)
      = (∑ a, ∑ b, x a * x b * Kt W x a b ^ 2) / h := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : ∑ c, x a * x b * x c * Wt W a b c * (Kt W x a b / h)
        = x a * x b * (∑ c, x c * Wt W a b c) * (Kt W x a b / h) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_; ring
    rw [this, show (∑ c, x c * Wt W a b c) = Kt W x a b from rfl]
    ring
  rw [e]; field_simp

include hp hh hhp in
theorem N2_Mk : N2 x (Mk W x) = Lam W x h / h := by
  unfold N2 Mk
  have e : ∑ v, ∑ c, x v * x c * (Kt W x v c / pmass 2 W x) ^ 2
      = (∑ a, ∑ b, x a * x b * Kt W x a b ^ 2) / pmass 2 W x ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, sumK2 hp hh, ← hhp]
  field_simp

include hp hh in
theorem E2_K : E2 W x (Kt W x) = h * Lam W x h := by
  rw [E2_eq]
  unfold Mk
  have e : ∑ a, ∑ b, x a * x b * (Kt W x a b / pmass 2 W x) * Kt W x a b
      = (∑ a, ∑ b, x a * x b * Kt W x a b ^ 2) / pmass 2 W x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, sumK2 hp hh]; field_simp

include hx hp in
theorem B2_nonneg (v c : X) : 0 ≤ B2 W x v c :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (πc_nonneg hx hp c a b) (Wt_nonneg _ _ _)

include hx hp hreg in
theorem B2_le_one (v c : X) : B2 W x v c ≤ 1 := by
  rw [← sum_πc hp hreg c]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_of_le_one_right (πc_nonneg hx hp c a b) (Wt_le_one _ _ _)

include hx hp hreg hh in
theorem N2_B2_le : N2 x (B2 W x) ≤ h * Lam W x h := by
  have h1 : N2 x (B2 W x) ≤ ∑ v, ∑ c, x v * x c * B2 W x v c := by
    unfold N2
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun c _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx v) (hx c))
    have := B2_nonneg hx hp v c
    have := B2_le_one hx hp hreg v c
    nlinarith
  refine h1.trans (le_of_eq ?_)
  have e : ∑ v, ∑ c, x v * x c * B2 W x v c
      = (∑ a, ∑ b, x a * x b * Kt W x a b ^ 2) / pmass 2 W x := by
    have l1 : ∑ v, ∑ c, x v * x c * B2 W x v c = ∑ v, ∑ c, ∑ a, ∑ b,
        x v * x c * x a * x b * Wt W c a b * Wt W v a b / pmass 2 W x := by
      unfold B2 πc
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have l2 : (∑ a, ∑ b, x a * x b * Kt W x a b ^ 2) / pmass 2 W x = ∑ a, ∑ b, ∑ v, ∑ c,
        x v * x c * x a * x b * Wt W c a b * Wt W v a b / pmass 2 W x := by
      unfold Kt
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Wt_rot a b c, Wt_rot a b v]; ring
    rw [l1, l2]
    calc ∑ v, ∑ c, ∑ a, ∑ b, x v * x c * x a * x b * Wt W c a b * Wt W v a b / pmass 2 W x
        = ∑ v, ∑ a, ∑ b, ∑ c, x v * x c * x a * x b * Wt W c a b * Wt W v a b
            / pmass 2 W x := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ a, ∑ v, ∑ b, ∑ c, x v * x c * x a * x b * Wt W c a b * Wt W v a b
            / pmass 2 W x := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
  rw [e, sumK2 hp hh]; field_simp

theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc; push Not at hc; nlinarith

include hx hp hreg hh hhp in
/-- **(8.Qcoin)**: `E_m Bnd ≤ [m + (2m + 2) t] Λ` with `t = z h`. -/
theorem Ex_Bnd_le (hz : 0 ≤ z) (m : ℕ) :
    Ex W x m (Bnd W x z) ≤ (m + (2 * m + 2) * (z * h)) * Lam W x h := by
  have hΛ : 0 ≤ Lam W x h := by
    have := sumK2 (W := W) (x := x) hp hh
    have h0 : 0 ≤ ∑ a, ∑ b, x a * x b * Kt W x a b ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hx a) (hx b)) (sq_nonneg _)
    have : 0 < pmass 2 W x * h := mul_pos hp hh
    nlinarith
  rw [Bnd_eq, Ex_Fcl hp hreg]
  have hH : ∑ c, x c * H0 W x z c = 2 * z * (h * Lam W x h) := by
    unfold H0
    rw [sum_Hstep hp hreg]
    simp only [mul_zero, Finset.sum_const_zero, zero_add]
    have e : E2 W x (fun a b => 2 * z * Kt W x a b) = 2 * z * E2 W x (Kt W x) := by
      unfold E2; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e, E2_K hp hh]
  have hj : ∀ j, E2 W x ((Gstep W x)^[j] (G0 W x z)) ≤ Lam W x h + 2 * z * (h * Lam W x h) := by
    intro j
    have e : (Gstep W x)^[j] (G0 W x z) = fun v c => (Gstep W x)^[j] (B2 W x) v c
        + (Gstep W x)^[j + 1] (fun v a => 2 * z * Kt W x v a) v c := by
      unfold G0
      rw [iter_Gstep_add, Function.iterate_succ_apply]
    rw [e, E2_add]
    refine add_le_add ?_ ?_
    · refine le_of_sq_le_sq' hΛ ((E2_iter_sq_le hx hp hreg _ j).trans ?_)
      rw [N2_Mk hp hh hhp]
      have := N2_B2_le hx hp hreg hh (W := W)
      calc Lam W x h / h * N2 x (B2 W x) ≤ Lam W x h / h * (h * Lam W x h) :=
            mul_le_mul_of_nonneg_left this (div_nonneg hΛ hh.le)
        _ = Lam W x h ^ 2 := by field_simp
    · refine le_of_sq_le_sq' (by positivity) ((E2_iter_sq_le hx hp hreg _ (j + 1)).trans ?_)
      rw [N2_Mk hp hh hhp]
      have e2 : N2 x (fun v a => 2 * z * Kt W x v a)
          = 4 * z ^ 2 * (pmass 2 W x * h * Lam W x h) := by
        rw [← sumK2 hp hh]
        unfold N2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [e2, ← hhp]
      field_simp
      ring_nf
      exact le_rfl
  calc ∑ c, x c * H0 W x z c + ∑ j ∈ range m, E2 W x ((Gstep W x)^[j] (G0 W x z))
      ≤ 2 * z * (h * Lam W x h) + ∑ j ∈ range m, (Lam W x h + 2 * z * (h * Lam W x h)) := by
        rw [hH]; exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => hj j)
    _ = (m + (2 * m + 2) * (z * h)) * Lam W x h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end norms

end

end Papers.turan_poisson_insertion.S8
