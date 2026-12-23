/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S6Basic

/-!
# Section 6: the scalar bound `Z_{ab} ≤ 1 - v_t f(a, b)`

From (5.1), `Z_{ab} ≤ exp(-t w₀ k(a,b))` with `w₀ = e^{-t²/2}`. Using `w₀ ≥ 1 - t²/2`,
concavity of `x ↦ 1 - e^{-u_t x}` on `[0, τ]` and the alternating Taylor bound
`(1 - e^{-u_t τ})/τ ≥ v_t`, this gives `Z_{ab} ≤ 1 - v_t f(a,b)` for `t ≤ t_η`, and trivially
for `t > t_η` (where `v_t = 0`). This is the first step of item (i) in the proof of (6.2).
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Real

public section

/-- The alternating Taylor bound `e^{-y} ≤ 1 - y + y²/2 - y³/6 + y⁴/24` for `0 ≤ y ≤ 1`. -/
theorem exp_neg_le_taylor {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
  have hb := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
    (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg h0,
    Nat.factorial] at hb
  have hb2 := (abs_le.1 hb).2
  norm_num at hb2
  have hy5 : 0 ≤ y ^ 5 := pow_nonneg h0 5
  nlinarith [mul_le_mul_of_nonneg_left h1 hy5]

/-- Concavity of `x ↦ 1 - e^{-u x}`: `e^{-u f} ≤ 1 - (f/τ)(1 - e^{-u τ})` for `0 ≤ f ≤ τ`. -/
theorem exp_neg_le_chord {u f τ : ℝ} (hτ : 0 < τ) (hf0 : 0 ≤ f) (hfτ : f ≤ τ) :
    exp (-(u * f)) ≤ 1 - f / τ * (1 - exp (-(u * τ))) := by
  have ha : 0 ≤ f / τ := div_nonneg hf0 hτ.le
  have hb : 0 ≤ 1 - f / τ := by rw [sub_nonneg, div_le_one hτ]; exact hfτ
  have h := convexOn_exp.2 (Set.mem_univ (-(u * τ))) (Set.mem_univ 0) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  have e : f / τ * -(u * τ) = -(u * f) := by field_simp
  rw [e] at h
  linarith

/-- **`Z_{ab} ≤ 1 - v_t f(a,b)`** from (5.1), for `k ≥ 0`, `f = min(k, τ)`, `0 < τ ≤ 1`,
`t_η ≤ 1`. -/
theorem Z_le_one_sub {Z k τ tη t : ℝ} (ht : 0 < t) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (htη1 : tη ≤ 1)
    (hk : 0 ≤ k) (hZ : Z ≤ exp (-(t * exp (-(t ^ 2) / 2) * k))) :
    Z ≤ 1 - vt τ tη t * min k τ := by
  set fv := min k τ
  have hf0 : 0 ≤ fv := le_min hk hτ.le
  have hfk : fv ≤ k := min_le_left _ _
  have hfτ : fv ≤ τ := min_le_right _ _
  unfold vt
  split_ifs with htt
  · have ht1 : t ≤ 1 := htt.trans htη1
    set u := ut t
    have hu0 : 0 ≤ u := by
      unfold u ut
      have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hu1 : u ≤ t := by unfold u ut; nlinarith [sq_nonneg t]
    have hw0 : 1 - t ^ 2 / 2 ≤ exp (-(t ^ 2) / 2) := by
      have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
    -- `t w₀ k ≥ u k ≥ u f`
    have hmono : u * fv ≤ t * exp (-(t ^ 2) / 2) * k := by
      have h1 : u * fv ≤ u * k := mul_le_mul_of_nonneg_left hfk hu0
      have h2 : u * k ≤ t * exp (-(t ^ 2) / 2) * k := by
        refine mul_le_mul_of_nonneg_right ?_ hk
        unfold u ut
        exact mul_le_mul_of_nonneg_left hw0 ht.le
      linarith
    have hstep1 : exp (-(t * exp (-(t ^ 2) / 2) * k)) ≤ exp (-(u * fv)) :=
      exp_le_exp.2 (by linarith)
    have hstep2 := exp_neg_le_chord (u := u) hτ hf0 hfτ
    -- the Taylor bound at `y = u τ ∈ [0, 1]`
    have hy0 : 0 ≤ u * τ := mul_nonneg hu0 hτ.le
    have hy1 : u * τ ≤ 1 := by
      calc u * τ ≤ 1 * 1 := mul_le_mul (hu1.trans ht1) hτ1 hτ.le zero_le_one
        _ = 1 := by ring
    have ht4 := exp_neg_le_taylor hy0 hy1
    have hv : τ * (u - τ * u ^ 2 / 2 + τ ^ 2 * u ^ 3 / 6 - τ ^ 3 * u ^ 4 / 24)
        ≤ 1 - exp (-(u * τ)) := by nlinarith
    have hfrac : fv / τ * (τ * (u - τ * u ^ 2 / 2 + τ ^ 2 * u ^ 3 / 6 - τ ^ 3 * u ^ 4 / 24))
        ≤ fv / τ * (1 - exp (-(u * τ))) :=
      mul_le_mul_of_nonneg_left hv (div_nonneg hf0 hτ.le)
    have e : fv / τ * (τ * (u - τ * u ^ 2 / 2 + τ ^ 2 * u ^ 3 / 6 - τ ^ 3 * u ^ 4 / 24))
        = (u - τ * u ^ 2 / 2 + τ ^ 2 * u ^ 3 / 6 - τ ^ 3 * u ^ 4 / 24) * fv := by
      field_simp
    rw [e] at hfrac
    linarith
  · have : exp (-(t * exp (-(t ^ 2) / 2) * k)) ≤ 1 := by
      rw [exp_le_one_iff]
      have := mul_nonneg (mul_nonneg ht.le (exp_pos (-(t ^ 2) / 2)).le) hk
      linarith
    linarith

end

end S6

end Papers.turan_poisson_insertion
