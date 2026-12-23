/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8First

/-!
# Corollary 8.5 (dilute limit)

Fix `t > 0` with `t < √e`, let `α = t²/2` and let `ζ > 0` solve `ζ = α e^{-2ζ}`. Then
`w_t = e^{-ζ}` is the unique positive solution of `w = exp(-t² w² / 2)`, and for every regular
triple pattern

`|w - w_t| ≤ K_{t,ζ} Λ`

with a constant `K_{t,ζ}` depending only on `t` and `ζ` (`w_near`). The lower bound is
`w ≥ exp(-ζ - e_0)`; the upper bound uses `E[(ζ - χ)_+] ≤ α (E[Bnd] + 2 e_1)` at the root and the
unit Lipschitz bound for `y ↦ e^{-y}` on `[0, ∞)`.

Consequently, along any sequence of regular triple patterns with `Λ → 0`, `w → w_t`
(`cor_8_5_tendsto`), and `A² p / 6` is eventually larger than `1/(6(1 - e^{-1/2})) - ε` for every
`ε > 0` (`cor_8_5_liminf`), where `1/(6(1 - e^{-1/2})) > 0.4235` (`bound_04235`).
-/

namespace Papers.turan_poisson_insertion.S8

open Finset Set Filter Topology

public section

/-! ### Real inequalities -/

/-- The unit Lipschitz bound: `e^{-a} - e^{-b} ≤ (b - a)_+` for `a ≥ 0`. -/
theorem exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) - Real.exp (-b) ≤ max (b - a) 0 := by
  rcases le_total b a with hab | hab
  · have : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
    have := le_max_right (b - a) 0
    linarith
  · have e : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := Real.add_one_le_exp (-(b - a))
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := Real.exp_pos (-a)
    have h4 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := le_max_left (b - a) 0
    rw [e]
    nlinarith

/-- The pointwise inequality behind `Em_le`. -/
theorem pt_bound2 {ζ χ₁ χ₂ Q B : ℝ} (hζ0 : 0 ≤ ζ) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hB : 1 - Q ≤ B) :
    Real.exp (-2 * ζ) ≤ Real.exp (-χ₁) * Real.exp (-χ₂) * Q
      + (B + 2 * ((max (χ₁ - ζ) 0 + max (χ₂ - ζ) 0) / 2)) := by
  have eS : Real.exp (-χ₁) * Real.exp (-χ₂) = Real.exp (-(χ₁ + χ₂)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [eS]
  have hl := exp_neg_sub_le (a := 2 * ζ) (b := χ₁ + χ₂) (by linarith)
  rw [show -(2 * ζ) = -2 * ζ by ring] at hl
  have hM : max (χ₁ + χ₂ - 2 * ζ) 0 ≤ max (χ₁ - ζ) 0 + max (χ₂ - ζ) 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have := le_max_left (χ₁ - ζ) 0; have := le_max_left (χ₂ - ζ) 0
    linarith
  have hM0 : 0 ≤ max (χ₁ + χ₂ - 2 * ζ) 0 := le_max_right _ _
  have hk : Real.exp (-2 * ζ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hk0 := Real.exp_pos (-2 * ζ)
  have h1 : Q * (Real.exp (-2 * ζ) - Real.exp (-(χ₁ + χ₂))) ≤ max (χ₁ + χ₂ - 2 * ζ) 0 := by
    have := mul_le_mul_of_nonneg_left hl hQ0
    nlinarith
  have h2 : Real.exp (-2 * ζ) * (1 - Q) ≤ 1 - Q := by nlinarith
  nlinarith

/-! ### The deficit at a node -/

section deficit

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ} {z : ℝ}
  (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)
  (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x)

include hdiag hx hz hp hreg in
/-- `(ζ - χ)_+ ≤ α (Bnd + 2 T[(χ - ζ)_+])`. -/
theorem Em_le {ζ : ℝ} (hζ : ζ = z ^ 2 * pmass 2 W x / 2 * Real.exp (-2 * ζ)) (hζ0 : 0 ≤ ζ)
    (c : X) (ℋ : List (X × ℝ)) :
    max (ζ - chi W x z c ℋ) 0
      ≤ z ^ 2 * pmass 2 W x / 2 * (Bnd W x z c ℋ + 2 * Tstep W x (Ep W x z ζ) c ℋ) := by
  set α := z ^ 2 * pmass 2 W x / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  have hE := Ep_nice hdiag hx hz (W := W) ζ
  have hB := Bnd_nonneg hdiag hx hz hp hreg c ℋ
  have hT0 : 0 ≤ Tstep W x (Ep W x z ζ) c ℋ := by
    have := Tstep_mono hx hp (Nice.const 0) hE (fun c ℋ => le_max_right _ _) c ℋ
    rwa [Tstep_const hp hreg] at this
  set G : X → X → ℝ → ℝ := fun a b θ => Real.exp (-chi W x z a (ℋ ++ [(c, θ)]))
      * Real.exp (-chi W x z b (ℋ ++ [(c, θ), (a, 1)])) * Qf W x z ℋ c a b θ with hG
  have hGc : Cθ G := integrand_cθ hdiag hx hz c ℋ
  set g₂ : X → X → ℝ → ℝ := fun a b θ => 2 * ((Ep W x z ζ a (ℋ ++ [(c, θ)])
      + Ep W x z ζ b (ℋ ++ [(c, θ), (a, 1)])) / 2)
  have hg₂ : Cθ g₂ := fun a b => continuous_const.mul (hE.cθ c ℋ a b)
  have hb : Cθ (bnd W x z ℋ c) := bnd_cont ℋ c
  have hsum : Avg W x (fun a b θ => G a b θ + (bnd W x z ℋ c a b θ + g₂ a b θ)) c
      = Avg W x G c + (Bnd W x z c ℋ + 2 * Tstep W x (Ep W x z ζ) c ℋ) := by
    rw [Avg_add (g₁ := G) (g₂ := fun a b θ => bnd W x z ℋ c a b θ + g₂ a b θ) hGc (hb.add hg₂),
      Avg_add hb hg₂]
    simp only [g₂]
    rw [Avg_const_mul (g := fun a b θ =>
      (Ep W x z ζ a (ℋ ++ [(c, θ)]) + Ep W x z ζ b (ℋ ++ [(c, θ), (a, 1)])) / 2)]
    rfl
  have h1 : Real.exp (-2 * ζ)
      ≤ Avg W x (fun a b θ => G a b θ + (bnd W x z ℋ c a b θ + g₂ a b θ)) c := by
    have := Avg_mono hx hp (fun _ _ => continuous_const) (hGc.add (hb.add hg₂)) c
      fun a b θ _ => pt_bound2 hζ0 (Qf_nonneg hdiag hx hz ℋ c a b θ)
        (Qf_le_one hdiag hx hz ℋ c a b θ) (one_sub_Qf_le hdiag hx hz ℋ c a b θ)
    rwa [Avg_const hp hreg] at this
  rw [hsum] at h1
  have key : ζ ≤ chi W x z c ℋ + α * (Bnd W x z c ℋ + 2 * Tstep W x (Ep W x z ζ) c ℋ) := by
    rw [chi_eq hdiag hx hz hp.ne' c ℋ]
    change ζ ≤ α * Avg W x G c + α * (Bnd W x z c ℋ + 2 * Tstep W x (Ep W x z ζ) c ℋ)
    have := mul_le_mul_of_nonneg_left h1 hα0
    have hζ' : ζ = α * Real.exp (-2 * ζ) := hζ
    linarith
  exact max_le (by linarith) (mul_nonneg hα0 (by positivity))

end deficit

/-! ### The quantitative estimate -/

/-- The constant `C_t` of the iterated recursion from depth `s`. -/
@[expose] noncomputable def Cs (t ζ : ℝ) (s : ℕ) : ℝ :=
  t ^ 2 / 2 * (1 - Real.exp (-2 * ζ))
    * (((s + 1) + (2 * s + 4) * t) / (1 - 2 * (t ^ 2 / 2) / Real.exp 1)
      + 2 * (1 + 2 * t) * (2 * (t ^ 2 / 2) / Real.exp 1) / (1 - 2 * (t ^ 2 / 2) / Real.exp 1) ^ 2)

/-- The constant `K_{t,ζ}` of `|w - w_t| ≤ K_{t,ζ} Λ`. -/
@[expose] noncomputable def Kd (t ζ : ℝ) : ℝ := max (Cs t ζ 0) (t ^ 2 / 2 * (2 * t + 2 * Cs t ζ 1))

theorem Lam_nonneg {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ}
    {h : ℝ} (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) (hh : 0 < h) : 0 ≤ Lam W x h := by
  have := sumK2 (W := W) (x := x) hp hh
  have h0 : 0 ≤ ∑ a, ∑ b, x a * x b * Kt W x a b ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hx a) (hx b)) (sq_nonneg _)
  have : 0 < pmass 2 W x * h := mul_pos hp hh
  nlinarith

/-- **Quantitative form of Corollary 8.5**: `|w - e^{-ζ}| ≤ K_{t,ζ} Λ`. -/
theorem w_near {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ}
    {h : ℝ} (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1)
    (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) {t ζ : ℝ} (ht : 0 < t)
    (hζ : ζ = t ^ 2 / 2 * Real.exp (-2 * ζ)) (hζ0 : 0 ≤ ζ)
    (hρ : 2 * (t ^ 2 / 2) / Real.exp 1 < 1) :
    |wF 2 W x h t - Real.exp (-ζ)| ≤ Kd t ζ * Lam W x h := by
  have hp := pmass_pos hdiag hx hsum
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hΛ0 := Lam_nonneg (W := W) hx0 hp hh
  set z : ℝ := t / h with hzdef
  have hz : 0 ≤ z := by positivity
  have hzh : z * h = t := by rw [hzdef]; field_simp
  have hαz : z ^ 2 * pmass 2 W x / 2 = t ^ 2 / 2 := by
    rw [← hhp, show z ^ 2 * h ^ 2 = (z * h) ^ 2 by ring, hzh]
  have hζ' : ζ = z ^ 2 * pmass 2 W x / 2 * Real.exp (-2 * ζ) := by rw [hαz]; exact hζ
  have hρ' : 2 * (z ^ 2 * pmass 2 W x / 2) / Real.exp 1 < 1 := by rw [hαz]; exact hρ
  have he0 : Ex W x 0 (Ep W x z ζ) ≤ Cs t ζ 0 * Lam W x h := by
    have := Ex_Ep_iter hdiag hx0 hz hp hreg hh hhp hsum hζ' hζ0 hρ' 0
    rw [hαz, hzh] at this
    exact this
  have he1 : Ex W x 1 (Ep W x z ζ) ≤ Cs t ζ 1 * Lam W x h := by
    have := Ex_Ep_iter hdiag hx0 hz hp hreg hh hhp hsum hζ' hζ0 hρ' 1
    rw [hαz, hzh] at this
    exact this
  have hB0 : Ex W x 0 (Bnd W x z) ≤ 2 * t * Lam W x h := by
    have := Ex_Bnd_le hx0 hp hreg hh hhp hz 0
    rw [hzh] at this
    push_cast at this
    linarith
  have he0' : 0 ≤ Ex W x 0 (Ep W x z ζ) := by
    have := Ex_mono hx0 hp hreg (Nice.const 0) (Ep_nice hdiag hx0 hz ζ)
      (fun c ℋ => le_max_right _ _) 0
    rwa [Ex_const hp hreg hsum] at this
  have hK0 : Cs t ζ 0 * Lam W x h ≤ Kd t ζ * Lam W x h :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ0
  have hK1 : t ^ 2 / 2 * (2 * t + 2 * Cs t ζ 1) * Lam W x h ≤ Kd t ζ * Lam W x h :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hΛ0
  have hwF : wF 2 W x h t = ∑ c, x c * wh W x z [] c := (sum_wh_nil hdiag).symm
  have hexp1 : Real.exp (-ζ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [abs_le]
  constructor
  · -- lower bound
    have hw := w_ge_exp hdiag hx0 hz hsum ζ
    have e : Real.exp (-ζ - Ex W x 0 (Ep W x z ζ))
        = Real.exp (-ζ) * Real.exp (-Ex W x 0 (Ep W x z ζ)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have h1 := Real.add_one_le_exp (-Ex W x 0 (Ep W x z ζ))
    have h2 := Real.exp_pos (-ζ)
    have h3 : Real.exp (-ζ) - Ex W x 0 (Ep W x z ζ)
        ≤ Real.exp (-ζ - Ex W x 0 (Ep W x z ζ)) := by
      rw [e]; nlinarith
    change -(Kd t ζ * Lam W x h) ≤ expect (lists 2 W) x z (ins (lists 2 W) x) - Real.exp (-ζ)
    linarith
  · -- upper bound
    set α := t ^ 2 / 2
    have hpt : ∀ c, x c * wh W x z [] c ≤ x c * Real.exp (-ζ)
        + α * (x c * Bnd W x z c [] + 2 * (x c * Tstep W x (Ep W x z ζ) c [])) := by
      intro c
      have h1 := exp_neg_sub_le (a := chi W x z c []) (b := ζ) (chi_nonneg hdiag hx0 hz c [])
      rw [exp_neg_chi hdiag hx0 hz] at h1
      have h2 := Em_le hdiag hx0 hz hp hreg hζ' hζ0 c []
      rw [hαz] at h2
      have h3 : wh W x z [] c ≤ Real.exp (-ζ)
          + α * (Bnd W x z c [] + 2 * Tstep W x (Ep W x z ζ) c []) := by linarith
      have := mul_le_mul_of_nonneg_left h3 (hx0 c)
      linarith
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hpt c
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hE0 : Ex W x 0 (Bnd W x z) = ∑ c, x c * Bnd W x z c [] := rfl
    have hE1 : Ex W x 1 (Ep W x z ζ) = ∑ c, x c * Tstep W x (Ep W x z ζ) c [] := rfl
    rw [← hE0, ← hE1] at hs
    have hα0 : 0 ≤ α := by positivity
    have h4 : α * (Ex W x 0 (Bnd W x z) + 2 * Ex W x 1 (Ep W x z ζ))
        ≤ α * (2 * t * Lam W x h + 2 * (Cs t ζ 1 * Lam W x h)) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0
    rw [hwF]
    nlinarith

/-! ### Existence and uniqueness of `w_t` -/

/-- For `α > 0` the equation `ζ = α e^{-2ζ}` has a solution `ζ > 0`. -/
theorem exists_zeta {α : ℝ} (hα : 0 < α) : ∃ ζ, 0 < ζ ∧ ζ = α * Real.exp (-2 * ζ) := by
  set f : ℝ → ℝ := fun ζ => ζ - α * Real.exp (-2 * ζ)
  have hf : ContinuousOn f (Icc 0 α) := by fun_prop
  have h0 : f 0 < 0 := by simp [f, hα]
  have h1 : 0 < f α := by
    simp only [f]
    have : Real.exp (-2 * α) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  obtain ⟨ζ, hζ, hfζ⟩ := intermediate_value_Icc hα.le hf ⟨h0.le, h1.le⟩
  refine ⟨ζ, lt_of_le_of_ne hζ.1 fun h => ?_, by simp only [f] at hfζ; linarith⟩
  subst h; linarith

/-- Uniqueness of the positive solution of `w = exp(-t² w²/2)`. -/
theorem wt_unique {t w₁ w₂ : ℝ} (h1 : 0 < w₁) (h2 : 0 < w₂)
    (e1 : w₁ = Real.exp (-(t ^ 2 * w₁ ^ 2 / 2))) (e2 : w₂ = Real.exp (-(t ^ 2 * w₂ ^ 2 / 2))) :
    w₁ = w₂ := by
  have key : ∀ {u v : ℝ}, 0 < u → u < v → u = Real.exp (-(t ^ 2 * u ^ 2 / 2)) →
      v = Real.exp (-(t ^ 2 * v ^ 2 / 2)) → False := by
    intro u v hu huv eu ev
    have : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu.le huv.le 2
    have : t ^ 2 * u ^ 2 ≤ t ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg t)
    have : Real.exp (-(t ^ 2 * v ^ 2 / 2)) ≤ Real.exp (-(t ^ 2 * u ^ 2 / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  rcases lt_trichotomy w₁ w₂ with h | h | h
  · exact (key h1 h e1 e2).elim
  · exact h
  · exact (key h2 h e2 e1).elim

/-- `w_t = e^{-ζ}` solves `w = exp(-t² w²/2)`. -/
theorem wt_eq {t ζ : ℝ} (hζ : ζ = t ^ 2 / 2 * Real.exp (-2 * ζ)) :
    Real.exp (-ζ) = Real.exp (-(t ^ 2 * Real.exp (-ζ) ^ 2 / 2)) := by
  congr 1
  have : Real.exp (-ζ) ^ 2 = Real.exp (-2 * ζ) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [this]
  linear_combination (-1 : ℝ) * hζ

/-! ### Sequences of patterns -/

section seq

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
  {W : ∀ n, (X n → ℕ) → Prop} {x : ∀ n, X n → ℝ} {h : ℕ → ℝ}
  (hdiag : ∀ n i, W n (Pi.single i (2 + 1))) (hx : ∀ n i, 0 < x n i)
  (hsum : ∀ n, ∑ i, x n i = 1) (hreg : ∀ n, Regular 2 (W n) (x n)) (hh : ∀ n, 0 < h n)
  (hhp : ∀ n, h n ^ 2 = pmass 2 (W n) (x n))
  (hΛ : Tendsto (fun n => Lam (W n) (x n) (h n)) atTop (𝓝 0))

include hdiag hx hsum hreg hh hhp hΛ in
theorem tendsto_w {t ζ : ℝ} (ht : 0 < t) (hζ : ζ = t ^ 2 / 2 * Real.exp (-2 * ζ))
    (hζ0 : 0 ≤ ζ) (hρ : 2 * (t ^ 2 / 2) / Real.exp 1 < 1) :
    Tendsto (fun n => wF 2 (W n) (x n) (h n) t) atTop (𝓝 (Real.exp (-ζ))) := by
  have hK : Tendsto (fun n => Kd t ζ * Lam (W n) (x n) (h n)) atTop (𝓝 0) := by
    simpa using hΛ.const_mul (Kd t ζ)
  have hb := fun n => abs_le.1
    (w_near (hdiag n) (hx n) (hsum n) (hreg n) (hh n) (hhp n) ht hζ hζ0 hρ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => Real.exp (-ζ)
      - Kd t ζ * Lam (W n) (x n) (h n)) (h := fun n => Real.exp (-ζ)
      + Kd t ζ * Lam (W n) (x n) (h n)) ?_ ?_ (fun n => ?_) (fun n => ?_)
  · simpa using (tendsto_const_nhds (x := Real.exp (-ζ))).sub hK
  · simpa using (tendsto_const_nhds (x := Real.exp (-ζ))).add hK
  · have := (hb n).1; dsimp only; linarith
  · have := (hb n).2; dsimp only; linarith

include hdiag hx hsum hreg hh hhp hΛ in
/-- **Corollary 8.5, first part**: for `0 < t < √e` the insertion probability converges to the
unique positive solution `w_t` of `w = exp(-t² w²/2)`, and `w_t ∈ (0,1)`. -/
theorem cor_8_5_tendsto {t : ℝ} (ht0 : 0 < t) (ht : t < Real.sqrt (Real.exp 1)) :
    ∃ wt : ℝ, (0 < wt ∧ wt < 1 ∧ wt = Real.exp (-(t ^ 2 * wt ^ 2 / 2)))
      ∧ (∀ w : ℝ, 0 < w → w = Real.exp (-(t ^ 2 * w ^ 2 / 2)) → w = wt)
      ∧ Tendsto (fun n => wF 2 (W n) (x n) (h n) t) atTop (𝓝 wt) := by
  obtain ⟨ζ, hζ0, hζ⟩ := exists_zeta (α := t ^ 2 / 2) (by positivity)
  have hρ : 2 * (t ^ 2 / 2) / Real.exp 1 < 1 := by
    have h1 : t ^ 2 < Real.exp 1 := by
      have := (Real.lt_sqrt ht0.le).1 ht
      exact this
    rw [div_lt_one (Real.exp_pos 1)]; linarith
  refine ⟨Real.exp (-ζ), ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), wt_eq hζ⟩,
    fun w hw ew => wt_unique hw (Real.exp_pos _) ew (wt_eq hζ),
    tendsto_w hdiag hx hsum hreg hh hhp hΛ ht0 hζ hζ0.le hρ⟩

include hdiag hx hsum hreg hh hhp hΛ in
/-- **Corollary 8.5, second part**: `liminf A² p / 6 ≥ 1/(6(1 - e^{-1/2}))`, in the form: for
every `ε > 0`, eventually `A² p / 6 > 1/(6(1 - e^{-1/2})) - ε`. -/
theorem cor_8_5_liminf {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 / (6 * (1 - Real.exp (-1 / 2))) - ε
      < (Amax 2 (W n) : ℝ) ^ 2 * pmass 2 (W n) (x n) / 6 := by
  -- choose `ζ < 1/2` with `ζ/(3(1 - e^{-ζ}))` close to its value at `1/2`
  set φ : ℝ → ℝ := fun ζ => ζ / (3 * (1 - Real.exp (-ζ))) with hφ
  have hφc : ContinuousAt φ (1 / 2) := by
    have : (3 * (1 - Real.exp (-(1 / 2 : ℝ)))) ≠ 0 := by
      have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      intro h0; linarith
    exact continuousAt_id.div (by fun_prop) this
  have hφ12 : φ (1 / 2) = 1 / (6 * (1 - Real.exp (-1 / 2))) := by
    simp only [hφ]; rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]; field_simp; ring
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1 hφc (ε / 2) (by linarith)
  set ζ : ℝ := 1 / 2 - min (δ / 2) (1 / 4) with hζdef
  have hm0 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hm1 : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hm2 : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
  have hζ0 : 0 < ζ := by linarith
  have hζ1 : ζ < 1 / 2 := by linarith
  have hφζ : φ (1 / 2) - ε / 2 < φ ζ := by
    have := hδφ (x := ζ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  -- the activity `t = √(2 ζ e^{2ζ})`
  set α : ℝ := ζ * Real.exp (2 * ζ) with hαdef
  have hα0 : 0 < α := by positivity
  set t : ℝ := Real.sqrt (2 * α) with htdef
  have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht2 : t ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
  have hζ : ζ = t ^ 2 / 2 * Real.exp (-2 * ζ) := by
    rw [ht2, show 2 * α / 2 = α by ring, hαdef, mul_assoc, ← Real.exp_add]; simp
  have hρ : 2 * (t ^ 2 / 2) / Real.exp 1 < 1 := by
    rw [ht2, div_lt_one (Real.exp_pos 1)]
    have : Real.exp (2 * ζ) < Real.exp 1 := Real.exp_lt_exp.2 (by linarith)
    have := Real.exp_pos (2 * ζ)
    rw [hαdef]; nlinarith
  have hw := tendsto_w hdiag hx hsum hreg hh hhp hΛ ht0 hζ hζ0.le hρ
  -- `α w² / (3 (1 - w))` converges to `φ ζ`
  have hwt1 : Real.exp (-ζ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlim : Tendsto (fun n => α * wF 2 (W n) (x n) (h n) t ^ 2
      / (3 * (1 - wF 2 (W n) (x n) (h n) t))) atTop
      (𝓝 (α * Real.exp (-ζ) ^ 2 / (3 * (1 - Real.exp (-ζ))))) :=
    ((hw.pow 2).const_mul α).div ((tendsto_const_nhds.sub hw).const_mul 3)
      (by intro h0; linarith)
  have hval : α * Real.exp (-ζ) ^ 2 / (3 * (1 - Real.exp (-ζ))) = φ ζ := by
    have : α * Real.exp (-ζ) ^ 2 = ζ := by
      rw [sq, ← Real.exp_add, hαdef, mul_assoc, ← Real.exp_add,
        show 2 * ζ + (-ζ + -ζ) = 0 by ring, Real.exp_zero, mul_one]
    rw [this]
  rw [hval] at hlim
  have hev1 := hlim.eventually_const_lt (show φ ζ - ε / 2 < φ ζ by linarith)
  have hev2 := hw.eventually_lt_const hwt1
  filter_upwards [hev1, hev2] with n h1 h2
  -- `A² p / 6 ≥ α w² / (3 (1 - w))`
  have hp := pmass_pos (hdiag n) (hx n) (hsum n)
  have hwpos := wF_pos (hdiag n) (by norm_num : 1 ≤ 2) (hx n) (hsum n) (hh n) ht0
  have hR := RF_inf_le (hdiag n) (by norm_num : 1 ≤ 2) (hx n) (hsum n) (hh n) (hhp n) ht0
  unfold RF at hR
  have hA : (0 : ℝ) < Amax 2 (W n) := by
    exact_mod_cast Amax_pos (hdiag n) (by norm_num) (hsum n)
  set w := wF 2 (W n) (x n) (h n) t
  have hAp : 0 < (Amax 2 (W n) : ℝ) ^ 2 * pmass 2 (W n) (x n) := by positivity
  rw [div_le_div_iff₀ hAp (by positivity)] at hR
  have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hf2, ht2] at hR
  set Y := (Amax 2 (W n) : ℝ) ^ 2 * pmass 2 (W n) (x n)
  have h3 : α * w ^ 2 / (3 * (1 - w)) ≤ Y / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

end seq

/-- `1/(6(1 - e^{-1/2})) > 0.4235`. -/
theorem bound_04235 : (0.4235 : ℝ) < 1 / (6 * (1 - Real.exp (-1 / 2))) := by
  have := Real.exp_bound (x := -1 / 2) (by rw [abs_of_neg (by norm_num)]; norm_num) (n := 10)
    (by norm_num)
  rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  have h1 : (0.60653 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := (abs_le.1 this).1
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring]
    linarith
  have h2 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

end

end Papers.turan_poisson_insertion.S8
