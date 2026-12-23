/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Two
public import Papers.turan_poisson_insertion.S8Second

/-!
# Theorem 8.1, first condition

For a regular triple pattern with `Λ ≤ 10⁻⁴` we have `A² p / 6 > 0.4003`.

Choose `ζ = 0.415`, `α = ζ e^{2ζ}` and `t = √(2α)`, so that `ζ = α e^{-2ζ}`. Then `t < 1.38`,
`ρ = 2α/e < 0.70025` and `C_t < 43.2`, so `e_0 ≤ 43.2 Λ` and `w ≥ exp(-0.415 - 0.00432)`.
Finally `A² p / 6 ≥ 1/(3 R(t)) = α w² / (3 (1 - w)) > 0.4003`. The numerical constants are
those of `coupling_cert.py`; the bounds for the exponential are Taylor bounds
(`Real.exp_bound`) and the comparisons are rational arithmetic (`norm_num`).
-/

namespace Papers.turan_poisson_insertion.S8

open Finset

public section

/-! ### Numerical bounds -/

theorem exp_083_lo : (2.2933187 : ℝ) ≤ Real.exp 0.83 := by
  have := Real.exp_bound (x := 0.83) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 12)
    (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.83)] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith [(abs_le.1 this).1]

theorem exp_083_hi : Real.exp 0.83 ≤ 2.2933188 := by
  have := Real.exp_bound (x := 0.83) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 12)
    (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.83)] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith [(abs_le.1 this).2]

theorem exp_041932_lo : (0.65749 : ℝ) ≤ Real.exp (-0.41932) := by
  have := Real.exp_bound (x := -0.41932) (by rw [abs_of_neg (by norm_num)]; norm_num) (n := 10)
    (by norm_num)
  rw [abs_of_neg (by norm_num : (-0.41932 : ℝ) < 0)] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith [(abs_le.1 this).1]

/-- The constant `C_t < 43.2` of the iterated recursion, for `ζ = 0.415`. -/
theorem C_bound {α k t ρ : ℝ} (hα : α ≤ 0.415 * 2.2933188)
    (hk : 1 / 2.2933188 ≤ k) (hk1 : k ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 1.38) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 0.70025) :
    α * (1 - k) * ((1 + 4 * t) / (1 - ρ) + 2 * (1 + 2 * t) * ρ / (1 - ρ) ^ 2) < 43.2 := by
  have h1 : 0 < 1 - ρ := by linarith
  calc α * (1 - k) * ((1 + 4 * t) / (1 - ρ) + 2 * (1 + 2 * t) * ρ / (1 - ρ) ^ 2)
      ≤ (0.415 * 2.2933188) * (1 - 1 / 2.2933188)
        * ((1 + 4 * 1.38) / (1 - 0.70025) + 2 * (1 + 2 * 1.38) * 0.70025 / (1 - 0.70025) ^ 2) := by
        have hk' : 0 ≤ 1 - k := by linarith
        gcongr
    _ < 43.2 := by norm_num

/-- **Theorem 8.1, first condition.** -/
theorem thm_8_1_first {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop}
    {x : X → ℝ} {h : ℝ} (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)
    (hΛ : Lam W x h ≤ 1 / 10000) :
    (0.4003 : ℝ) < (Amax 2 W : ℝ) ^ 2 * pmass 2 W x / 6 := by
  have hp := pmass_pos hdiag hx hsum
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set ζ : ℝ := 0.415 with hζdef
  set α : ℝ := ζ * Real.exp (2 * ζ) with hαdef
  have hE : Real.exp (2 * ζ) = Real.exp 0.83 := by rw [hζdef]; norm_num
  have hElo := exp_083_lo
  have hEhi := exp_083_hi
  have hα0 : 0 < α := by rw [hαdef]; positivity
  have hαlo : 0.415 * 2.2933187 ≤ α := by rw [hαdef, hE, hζdef]; nlinarith
  have hαhi : α ≤ 0.415 * 2.2933188 := by rw [hαdef, hE, hζdef]; nlinarith
  set t : ℝ := Real.sqrt (2 * α) with htdef
  have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht2 : t ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
  have ht : t ≤ 1.38 := by
    rw [htdef, show (1.38 : ℝ) = Real.sqrt (1.38 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set z : ℝ := t / h with hzdef
  have hz : 0 ≤ z := by positivity
  have hzh : z * h = t := by rw [hzdef]; field_simp
  have hαz : z ^ 2 * pmass 2 W x / 2 = α := by
    rw [← hhp, show z ^ 2 * h ^ 2 = (z * h) ^ 2 by ring, hzh, ht2]; ring
  have hk : Real.exp (-2 * ζ) = 1 / Real.exp 0.83 := by
    rw [← hE, one_div, ← Real.exp_neg]; ring_nf
  have hζ : ζ = z ^ 2 * pmass 2 W x / 2 * Real.exp (-2 * ζ) := by
    rw [hαz, hαdef, mul_assoc, ← Real.exp_add]; simp
  have hζ0 : 0 ≤ ζ := by rw [hζdef]; norm_num
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hρ : 2 * α / Real.exp 1 ≤ 0.70025 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hρ1 : 2 * (z ^ 2 * pmass 2 W x / 2) / Real.exp 1 < 1 := by rw [hαz]; linarith
  -- `e_0 ≤ C_t Λ`
  have hiter := Ex_Ep_iter hdiag hx0 hz hp hreg hh hhp hsum hζ hζ0 hρ1 0
  rw [hαz, hzh] at hiter
  push_cast at hiter
  have hklo : 1 / 2.2933188 ≤ Real.exp (-2 * ζ) := by
    rw [hk]; exact one_div_le_one_div_of_le (Real.exp_pos _) hEhi
  have hk1 : Real.exp (-2 * ζ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hC := C_bound hαhi hklo hk1 ht0.le ht (by positivity) hρ
  have hΛ0 : 0 ≤ Lam W x h := by
    have := sumK2 (W := W) (x := x) hp hh
    have h0 : 0 ≤ ∑ a, ∑ b, x a * x b * Kt W x a b ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hx0 a) (hx0 b)) (sq_nonneg _)
    have : 0 < pmass 2 W x * h := mul_pos hp hh
    nlinarith
  have he0 : Ex W x 0 (Ep W x z ζ) ≤ 43.2 / 10000 := by
    refine hiter.trans ?_
    rw [show (0 : ℝ) + 1 + (2 * 0 + 4) * t = 1 + 4 * t by ring]
    have := mul_le_mul_of_nonneg_right hC.le hΛ0
    have := mul_le_mul_of_nonneg_left hΛ (by norm_num : (0 : ℝ) ≤ 43.2)
    nlinarith
  -- `w ≥ exp(-0.41932)`
  have hw := w_ge_exp hdiag hx0 hz hsum ζ
  have hwF : wF 2 W x h t = expect (lists 2 W) x z (ins (lists 2 W) x) := rfl
  rw [← hwF] at hw
  have hwlo : (0.65749 : ℝ) ≤ wF 2 W x h t := by
    refine exp_041932_lo.trans (le_trans ?_ hw)
    exact Real.exp_le_exp.2 (by rw [hζdef]; linarith)
  -- `A² p / 6 ≥ α w² / (3 (1 - w))`
  have hwpos := wF_pos hdiag (by norm_num : 1 ≤ 2) hx hsum hh ht0
  have hR := RF_inf_le hdiag (by norm_num : 1 ≤ 2) hx hsum hh hhp ht0
  unfold RF at hR
  have hA : (0 : ℝ) < Amax 2 W := by exact_mod_cast Amax_pos hdiag (by norm_num) hsum
  set w := wF 2 W x h t
  have hAp : 0 < (Amax 2 W : ℝ) ^ 2 * pmass 2 W x := by positivity
  rw [div_le_div_iff₀ hAp (by positivity)] at hR
  have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hf2, ht2] at hR
  set Y := (Amax 2 W : ℝ) ^ 2 * pmass 2 W x
  have hw2 : (0.65749 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hwlo 2
  have h1 : 2 * (0.415 * 2.2933187) * 0.65749 ^ 2 ≤ 2 * α * w ^ 2 :=
    mul_le_mul (by linarith) hw2 (by norm_num) (by linarith)
  have h2 : (1 - w) * Y ≤ (1 - 0.65749) * Y := mul_le_mul_of_nonneg_right (by linarith) hAp.le
  have h3 : 2 * (2 * α * w ^ 2) ≤ 2 * (1 - w) * Y := hR
  have h4 : 2 * (0.415 * 2.2933187) * 0.65749 ^ 2 ≤ (1 - 0.65749) * Y := by linarith
  norm_num at h4 ⊢
  linarith

/-- **Theorem 8.1.** For a regular triple pattern, `A² p / 6 > 0.4` under either condition
`Λ ≤ 10⁻⁴` or `E* exp(-½ e^{-1/8} k(a,b)) ≤ 0.694`. The void bound (5.1) at `t = 1/2` is a
hypothesis; it is used only for the second condition. -/
theorem thm_8_1 {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop}
    {x : X → ℝ} {h : ℝ} (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)
    (hZab : ZabBound W x h (1 / 2))
    (hcond : Lam W x h ≤ 1 / 10000 ∨
      Estar W x (fun a b => Real.exp (-(1 / 2 * Real.exp (-1 / 8) * kt W x h a b))) ≤ 0.694) :
    (0.4 : ℝ) < (Amax 2 W : ℝ) ^ 2 * pmass 2 W x / 6 := by
  rcases hcond with hc | hc
  · have := thm_8_1_first hdiag hx hsum hreg hh hhp hc
    linarith
  · have := thm_8_1_second hdiag hx hsum hreg hh hhp hZab hc
    linarith

end

end Papers.turan_poisson_insertion.S8
