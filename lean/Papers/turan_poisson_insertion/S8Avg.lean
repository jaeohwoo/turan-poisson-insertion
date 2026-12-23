/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Lemma82

/-!
# The path process (Section 8.2) as an operator on functions of a node

A node of the path process is a pair `(c, ℋ)` of a current label and a history. A step samples
`(a,b) ∼ π_c` and `θ` uniform on `[0,1]`, and a fair coin selects the first child
`(a, ℋ + c_θ)` or the second child `(b, ℋ + c_θ + a₁)`. We encode the law of the process by the
averaging operators

* `Avg g c = ∫₀¹ ∑_{a,b} π_c(a,b) g(a,b,θ) dθ` (one step without the coin),
* `Tstep F (c,ℋ) = Avg (½[F(a, ℋ + c_θ) + F(b, ℋ + c_θ + a₁)]) c` (one step with the coin),
* `Ex m F = ∑_c x_c (Tstep^m F)(c, ∅)`, the expectation of `F` at depth `m`.

Only finitely many steps are ever used. All integrands are continuous in `θ`; the class `Nice`
(continuous in every strength of the history and bounded on histories of each length) is
preserved by `Tstep`, by dominated convergence.

Main results: linearity, monotonicity and Jensen's inequality for `Avg`, `Tstep` and `Ex`;
`Nice.tstep`.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset Set MeasureTheory intervalIntegral Filter Topology

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ)

/-- One step without the coin: `Avg g c = ∫₀¹ ∑_{a,b} π_c(a,b) g(a,b,θ) dθ`. -/
@[expose] noncomputable def Avg (g : X → X → ℝ → ℝ) (c : X) : ℝ :=
  ∫ θ in (0 : ℝ)..1, ∑ a, ∑ b, πc W x c a b * g a b θ

/-- One step of the path process with a fair coin for the direction. -/
@[expose] noncomputable def Tstep (F : X → List (X × ℝ) → ℝ) (c : X) (ℋ : List (X × ℝ)) : ℝ :=
  Avg W x (fun a b θ => (F a (ℋ ++ [(c, θ)]) + F b (ℋ ++ [(c, θ), (a, 1)])) / 2) c

/-- The expectation of `F` at depth `m` of the path process started at a label of law `x` with
empty history. -/
@[expose] noncomputable def Ex (m : ℕ) (F : X → List (X × ℝ) → ℝ) : ℝ :=
  ∑ c, x c * (Tstep W x)^[m] F c []

/-- Functions of a node that are continuous in every strength of the history and bounded on
histories of each length. -/
structure Nice (F : X → List (X × ℝ) → ℝ) : Prop where
  cont : ∀ c (ℋ₀ : List (X × ℝ)) v ℋ₁, Continuous fun θ => F c (ℋ₀ ++ (v, θ) :: ℋ₁)
  bdd : ∀ L : ℕ, ∃ B, ∀ c (ℋ : List (X × ℝ)), ℋ.length = L → |F c ℋ| ≤ B

variable {W x}

/-! ### The conditional Palm law -/

section palm

variable (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x)

include hx hp in
theorem πc_nonneg (c a b : X) : 0 ≤ πc W x c a b := by
  unfold πc
  have := Wt_nonneg (W := W) c a b
  have := hx a; have := hx b
  positivity

theorem πc_symm (c a b : X) : πc W x c a b = πc W x c b a := by
  unfold πc; rw [Wt_swap23]; ring

include hp hreg in
theorem sum_πc (c : X) : ∑ a, ∑ b, πc W x c a b = 1 := by
  unfold πc
  simp_rw [← Finset.sum_div]
  rw [regular_sum hreg c, div_self hp.ne']

end palm

/-! ### The averaging operator `Avg` -/

/-- Continuity in `θ` of each integrand. -/
@[expose] def Cθ (g : X → X → ℝ → ℝ) : Prop := ∀ a b, Continuous (g a b)

theorem integrand_cont {g : X → X → ℝ → ℝ} (hg : Cθ g) (c : X) :
    Continuous fun θ => ∑ a, ∑ b, πc W x c a b * g a b θ :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (hg a b)

omit [Fintype X] [DecidableEq X] in
theorem Cθ.add {g₁ g₂ : X → X → ℝ → ℝ} (h₁ : Cθ g₁) (h₂ : Cθ g₂) :
    Cθ fun a b θ => g₁ a b θ + g₂ a b θ := fun a b => (h₁ a b).add (h₂ a b)

theorem Avg_add {g₁ g₂ : X → X → ℝ → ℝ} (h₁ : Cθ g₁) (h₂ : Cθ g₂) (c : X) :
    Avg W x (fun a b θ => g₁ a b θ + g₂ a b θ) c = Avg W x g₁ c + Avg W x g₂ c := by
  unfold Avg
  rw [← intervalIntegral.integral_add ((integrand_cont h₁ c).intervalIntegrable _ _)
    ((integrand_cont h₂ c).intervalIntegrable _ _)]
  congr 1; funext θ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem Avg_const_mul (k : ℝ) (g : X → X → ℝ → ℝ) (c : X) :
    Avg W x (fun a b θ => k * g a b θ) c = k * Avg W x g c := by
  unfold Avg
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext θ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

section avg

variable (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x)

include hp hreg in
theorem Avg_const (k : ℝ) (c : X) : Avg W x (fun _ _ _ => k) c = k := by
  unfold Avg
  have : ∑ a, ∑ b, πc W x c a b * k = k := by
    simp_rw [← Finset.sum_mul]
    rw [sum_πc hp hreg c, one_mul]
  simp only [this, intervalIntegral.integral_const, sub_zero, one_smul]

include hx hp in
theorem Avg_mono {g₁ g₂ : X → X → ℝ → ℝ} (h₁ : Cθ g₁) (h₂ : Cθ g₂) (c : X)
    (h : ∀ a b, ∀ θ ∈ Icc (0 : ℝ) 1, g₁ a b θ ≤ g₂ a b θ) : Avg W x g₁ c ≤ Avg W x g₂ c := by
  unfold Avg
  refine intervalIntegral.integral_mono_on zero_le_one
    ((integrand_cont h₁ c).intervalIntegrable _ _)
    ((integrand_cont h₂ c).intervalIntegrable _ _) fun θ hθ => ?_
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h a b θ hθ) (πc_nonneg hx hp c a b)

include hp hreg in
theorem Avg_sub_const {g : X → X → ℝ → ℝ} (hg : Cθ g) (k : ℝ) (c : X) :
    Avg W x (fun a b θ => g a b θ - k) c = Avg W x g c - k := by
  have h := Avg_add (W := W) (x := x) (g₁ := g) (g₂ := fun _ _ _ => -k) hg
    (fun _ _ => continuous_const) c
  rw [Avg_const hp hreg] at h
  have e : (fun a b θ => g a b θ - k) = fun a b θ => g a b θ + -k := by
    funext a b θ; ring
  rw [e, h]; ring

include hx hp hreg in
/-- Jensen's inequality for the exponential: `exp (Avg g) ≤ Avg (exp ∘ g)`. -/
theorem exp_Avg_le {g : X → X → ℝ → ℝ} (hg : Cθ g) (c : X) :
    Real.exp (Avg W x g c) ≤ Avg W x (fun a b θ => Real.exp (g a b θ)) c := by
  set m := Avg W x g c
  have hlin : Cθ fun a b θ => Real.exp m + Real.exp m * (g a b θ - m) := fun a b =>
    continuous_const.add (continuous_const.mul ((hg a b).sub continuous_const))
  have h1 : Avg W x (fun a b θ => Real.exp m + Real.exp m * (g a b θ - m)) c = Real.exp m := by
    have h := Avg_add (W := W) (x := x) (g₁ := fun _ _ _ => Real.exp m)
      (g₂ := fun a b θ => Real.exp m * (g a b θ - m)) (fun _ _ => continuous_const)
      (fun a b => continuous_const.mul ((hg a b).sub continuous_const)) c
    rw [h, Avg_const hp hreg, Avg_const_mul (g := fun a b θ => g a b θ - m),
      Avg_sub_const hp hreg hg]
    ring
  rw [← h1]
  refine Avg_mono hx hp hlin (fun a b => (hg a b).rexp) c fun a b θ _ => ?_
  have := Real.add_one_le_exp (g a b θ - m)
  have e : Real.exp (g a b θ) = Real.exp m * Real.exp (g a b θ - m) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  nlinarith [Real.exp_pos m]

include hx hp hreg in
/-- `|Avg g| ≤ B` when `|g| ≤ B` on `[0,1]`. -/
theorem abs_Avg_le {g : X → X → ℝ → ℝ} (hg : Cθ g) (c : X) {B : ℝ}
    (h : ∀ a b, ∀ θ ∈ Icc (0 : ℝ) 1, |g a b θ| ≤ B) : |Avg W x g c| ≤ B := by
  rw [abs_le]
  constructor
  · have := Avg_mono hx hp (fun _ _ => continuous_const) hg c fun a b θ hθ =>
      (neg_le_of_abs_le (h a b θ hθ))
    rwa [Avg_const hp hreg] at this
  · have := Avg_mono hx hp hg (fun _ _ => continuous_const) c fun a b θ hθ =>
      (le_of_abs_le (h a b θ hθ))
    rwa [Avg_const hp hreg] at this

/-- `∫₀¹ ∑ π (A + cl θ B) dθ = ∑ π A + ½ ∑ π B`. -/
theorem Avg_affine (A B : X → X → ℝ) (c : X) :
    Avg W x (fun a b θ => A a b + cl θ * B a b) c
      = ∑ a, ∑ b, πc W x c a b * A a b + 1 / 2 * ∑ a, ∑ b, πc W x c a b * B a b := by
  have hA : Cθ fun a b (_ : ℝ) => A a b := fun _ _ => continuous_const
  have hB : Cθ fun a b θ => cl θ * B a b := fun _ _ => continuous_cl.mul continuous_const
  rw [Avg_add (W := W) (x := x) (g₁ := fun a b _ => A a b) (g₂ := fun a b θ => cl θ * B a b)
    hA hB]
  congr 1
  · unfold Avg
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  · unfold Avg
    have e : ∀ θ, ∑ a, ∑ b, πc W x c a b * (cl θ * B a b)
        = cl θ * ∑ a, ∑ b, πc W x c a b * B a b := by
      intro θ; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_congr (g := fun θ => θ) fun θ hθ => by
      rw [Set.uIcc_of_le zero_le_one] at hθ
      exact cl_of_mem hθ.1 hθ.2]
    rw [integral_id]; norm_num

end avg

/-! ### The class `Nice` and the one-step operator -/

omit [Fintype X] [DecidableEq X] in
theorem Nice.cθ {F : X → List (X × ℝ) → ℝ} (hF : Nice F) (c : X) (ℋ : List (X × ℝ)) :
    Cθ fun a b θ => (F a (ℋ ++ [(c, θ)]) + F b (ℋ ++ [(c, θ), (a, 1)])) / 2 :=
  fun a b => ((hF.cont a ℋ c []).add (hF.cont b ℋ c [(a, 1)])).div_const 2

omit [Fintype X] [DecidableEq X] in
theorem Nice.const (k : ℝ) : Nice fun (_ : X) (_ : List (X × ℝ)) => k :=
  ⟨fun _ _ _ _ => continuous_const, fun _ => ⟨|k|, fun _ _ _ => le_rfl⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem Nice.add {F G : X → List (X × ℝ) → ℝ} (hF : Nice F) (hG : Nice G) :
    Nice fun c ℋ => F c ℋ + G c ℋ := by
  refine ⟨fun c ℋ₀ v ℋ₁ => (hF.cont c ℋ₀ v ℋ₁).add (hG.cont c ℋ₀ v ℋ₁), fun L => ?_⟩
  obtain ⟨B₁, h₁⟩ := hF.bdd L
  obtain ⟨B₂, h₂⟩ := hG.bdd L
  exact ⟨B₁ + B₂, fun c ℋ hL => (abs_add_le _ _).trans (add_le_add (h₁ c ℋ hL) (h₂ c ℋ hL))⟩

omit [Fintype X] [DecidableEq X] in
theorem Nice.const_mul {F : X → List (X × ℝ) → ℝ} (hF : Nice F) (k : ℝ) :
    Nice fun c ℋ => k * F c ℋ := by
  refine ⟨fun c ℋ₀ v ℋ₁ => continuous_const.mul (hF.cont c ℋ₀ v ℋ₁), fun L => ?_⟩
  obtain ⟨B, hB⟩ := hF.bdd L
  exact ⟨|k| * B, fun c ℋ hL => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB c ℋ hL) (abs_nonneg k)⟩

omit [Fintype X] [DecidableEq X] in
theorem Nice.comp {F : X → List (X × ℝ) → ℝ} (hF : Nice F) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Nice fun c ℋ => φ (F c ℋ) := by
  refine ⟨fun c ℋ₀ v ℋ₁ => hφ.comp (hF.cont c ℋ₀ v ℋ₁), fun L => ?_⟩
  obtain ⟨B, hB⟩ := hF.bdd L
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hφ.continuousOn
  exact ⟨C, fun c ℋ hL => by
    have := hC (F c ℋ) (abs_le.1 (hB c ℋ hL))
    simpa [Real.norm_eq_abs] using this⟩

section tstep

variable (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x)

include hx hp hreg in
/-- `Tstep` preserves `Nice` (dominated convergence in each strength). -/
theorem Nice.tstep {F : X → List (X × ℝ) → ℝ} (hF : Nice F) : Nice (Tstep W x F) := by
  constructor
  · intro c ℋ₀ v ℋ₁
    obtain ⟨B₁, h₁⟩ := hF.bdd (ℋ₀.length + ℋ₁.length + 2)
    obtain ⟨B₂, h₂⟩ := hF.bdd (ℋ₀.length + ℋ₁.length + 3)
    unfold Tstep Avg
    set G : ℝ → ℝ → ℝ := fun σ θ => ∑ a, ∑ b, πc W x c a b *
      ((F a (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ)]) + F b (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ), (a, 1)])) / 2)
      with hG
    change Continuous fun σ => ∫ θ in (0 : ℝ)..1, G σ θ
    have e1 : ∀ (σ θ : ℝ), ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ)] = ℋ₀ ++ (v, σ) :: (ℋ₁ ++ [(c, θ)]) :=
      fun _ _ => by simp
    have e2 : ∀ (σ θ : ℝ) (a : X), ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ), (a, 1)]
        = ℋ₀ ++ (v, σ) :: (ℋ₁ ++ [(c, θ), (a, 1)]) := fun _ _ _ => by simp
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => max B₁ B₂)
      ?_ ?_ intervalIntegrable_const ?_
    · intro σ
      exact (integrand_cont (hF.cθ c (ℋ₀ ++ (v, σ) :: ℋ₁)) c).aestronglyMeasurable
    · intro σ
      refine Filter.Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |∑ b, πc W x c a b * ((F a (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ)])
              + F b (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ), (a, 1)])) / 2)|
          ≤ ∑ a, ∑ b, πc W x c a b * max B₁ B₂ := by
            refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_of_nonneg (πc_nonneg hx hp c a b)]
            refine mul_le_mul_of_nonneg_left ?_ (πc_nonneg hx hp c a b)
            have ha := h₁ a (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ)]) (by simp; omega)
            have hb := h₂ b (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ), (a, 1)]) (by simp; omega)
            rw [abs_div, abs_two]
            have := abs_add_le (F a (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ)]))
              (F b (ℋ₀ ++ (v, σ) :: ℋ₁ ++ [(c, θ), (a, 1)]))
            have := le_max_left B₁ B₂
            have := le_max_right B₁ B₂
            rw [div_le_iff₀ two_pos]
            linarith
        _ = max B₁ B₂ := by
            simp_rw [← Finset.sum_mul]; rw [sum_πc hp hreg c, one_mul]
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        continuous_const.mul (Continuous.div_const (Continuous.add ?_ ?_) 2)
      · simp_rw [e1 _ θ]; exact hF.cont a ℋ₀ v _
      · simp_rw [e2 _ θ a]; exact hF.cont b ℋ₀ v _
  · intro L
    obtain ⟨B₁, h₁⟩ := hF.bdd (L + 1)
    obtain ⟨B₂, h₂⟩ := hF.bdd (L + 2)
    refine ⟨max B₁ B₂, fun c ℋ hL => ?_⟩
    refine abs_Avg_le hx hp hreg (hF.cθ c ℋ) c fun a b θ _ => ?_
    have ha := h₁ a (ℋ ++ [(c, θ)]) (by simp [hL])
    have hb := h₂ b (ℋ ++ [(c, θ), (a, 1)]) (by simp [hL])
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    have := abs_add_le (F a (ℋ ++ [(c, θ)])) (F b (ℋ ++ [(c, θ), (a, 1)]))
    have := le_max_left B₁ B₂
    have := le_max_right B₁ B₂
    linarith

include hx hp hreg in
theorem Nice.iterate {F : X → List (X × ℝ) → ℝ} (hF : Nice F) (m : ℕ) :
    Nice ((Tstep W x)^[m] F) := by
  induction m generalizing F with
  | zero => exact hF
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (hF.tstep hx hp hreg)

include hx hp in
theorem Tstep_mono {F G : X → List (X × ℝ) → ℝ} (hF : Nice F) (hG : Nice G)
    (h : ∀ c ℋ, F c ℋ ≤ G c ℋ) (c : X) (ℋ : List (X × ℝ)) : Tstep W x F c ℋ ≤ Tstep W x G c ℋ :=
  Avg_mono hx hp (hF.cθ c ℋ) (hG.cθ c ℋ) c fun a b θ _ => by
    have := h a (ℋ ++ [(c, θ)]); have := h b (ℋ ++ [(c, θ), (a, 1)]); linarith

theorem Tstep_add {F G : X → List (X × ℝ) → ℝ} (hF : Nice F) (hG : Nice G) :
    Tstep W x (fun c ℋ => F c ℋ + G c ℋ) = fun c ℋ => Tstep W x F c ℋ + Tstep W x G c ℋ := by
  funext c ℋ
  unfold Tstep
  rw [← Avg_add (hF.cθ c ℋ) (hG.cθ c ℋ)]
  congr 1; funext a b θ; beta_reduce; ring

theorem Tstep_const_mul (F : X → List (X × ℝ) → ℝ) (k : ℝ) :
    Tstep W x (fun c ℋ => k * F c ℋ) = fun c ℋ => k * Tstep W x F c ℋ := by
  funext c ℋ
  unfold Tstep
  rw [← Avg_const_mul]
  congr 1; funext a b θ; beta_reduce; ring

include hp hreg in
theorem Tstep_const (k : ℝ) : Tstep W x (fun _ _ => k) = fun _ _ => k := by
  funext c ℋ
  unfold Tstep
  simp only [add_self_div_two]
  exact Avg_const hp hreg k c

include hx hp hreg in
theorem iterate_mono {F G : X → List (X × ℝ) → ℝ} (hF : Nice F) (hG : Nice G)
    (h : ∀ c ℋ, F c ℋ ≤ G c ℋ) (m : ℕ) (c : X) (ℋ : List (X × ℝ)) :
    (Tstep W x)^[m] F c ℋ ≤ (Tstep W x)^[m] G c ℋ := by
  induction m generalizing F G with
  | zero => exact h c ℋ
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hF.tstep hx hp hreg) (hG.tstep hx hp hreg) (Tstep_mono hx hp hF hG h)

include hx hp hreg in
theorem iterate_add {F G : X → List (X × ℝ) → ℝ} (hF : Nice F) (hG : Nice G) (m : ℕ) :
    (Tstep W x)^[m] (fun c ℋ => F c ℋ + G c ℋ)
      = fun c ℋ => (Tstep W x)^[m] F c ℋ + (Tstep W x)^[m] G c ℋ := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Tstep_add hF hG]
    exact ih (hF.tstep hx hp hreg) (hG.tstep hx hp hreg)

theorem iterate_const_mul (F : X → List (X × ℝ) → ℝ) (k : ℝ) (m : ℕ) :
    (Tstep W x)^[m] (fun c ℋ => k * F c ℋ) = fun c ℋ => k * (Tstep W x)^[m] F c ℋ := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tstep_const_mul]
    exact ih _

include hp hreg in
theorem iterate_const (k : ℝ) (m : ℕ) : (Tstep W x)^[m] (fun _ _ => k) = fun _ _ => k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Tstep_const hp hreg, ih]

/-! ### The expectation at depth `m` -/

theorem Ex_succ (m : ℕ) (F : X → List (X × ℝ) → ℝ) : Ex W x (m + 1) F = Ex W x m (Tstep W x F) :=
  rfl

theorem Ex_zero (F : X → List (X × ℝ) → ℝ) : Ex W x 0 F = ∑ c, x c * F c [] := rfl

include hx hp hreg in
theorem Ex_mono {F G : X → List (X × ℝ) → ℝ} (hF : Nice F) (hG : Nice G)
    (h : ∀ c ℋ, F c ℋ ≤ G c ℋ) (m : ℕ) : Ex W x m F ≤ Ex W x m G :=
  Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (iterate_mono hx hp hreg hF hG h m c []) (hx c)

include hx hp hreg in
theorem Ex_add {F G : X → List (X × ℝ) → ℝ} (hF : Nice F) (hG : Nice G) (m : ℕ) :
    Ex W x m (fun c ℋ => F c ℋ + G c ℋ) = Ex W x m F + Ex W x m G := by
  unfold Ex
  rw [iterate_add hx hp hreg hF hG, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_; ring

theorem Ex_const_mul (F : X → List (X × ℝ) → ℝ) (k : ℝ) (m : ℕ) :
    Ex W x m (fun c ℋ => k * F c ℋ) = k * Ex W x m F := by
  unfold Ex
  rw [iterate_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_; ring

include hp hreg in
theorem Ex_const (hsum : ∑ i, x i = 1) (k : ℝ) (m : ℕ) : Ex W x m (fun _ _ => k) = k := by
  unfold Ex
  rw [iterate_const hp hreg]
  simp_rw [← Finset.sum_mul]; rw [hsum, one_mul]

end tstep

end

end Papers.turan_poisson_insertion.S8
