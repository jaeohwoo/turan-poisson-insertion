/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Defs
public import Papers.turan_poisson_insertion.Main

/-!
# Theorem 8.1, second condition

For a regular triple pattern, if `E* exp(-½ e^{-1/8} k(a,b)) ≤ 0.694` then `A²p/6 > 0.4005`.
The void bound (5.1) `Z_t(a,b) ≤ exp(-t w₀ k(a,b))`, `w₀ = e^{-t²/2}`, is proved in Section 5;
here it enters as the hypothesis `ZabBound W x h (1/2)`, at the single activity `t = 1/2` used.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

/-- The void bound (5.1) at activity `t`: `Z_t(a,b) ≤ exp(-t w₀ k(a,b))` with
`w₀ = exp(-t²/2)`. -/
@[expose] def ZabBound (W : (X → ℕ) → Prop) (x : X → ℝ) (h t : ℝ) : Prop :=
  ∀ a b, ZF 2 W x h t (unit a + unit b) ≤ Real.exp (-(t * Real.exp (-t ^ 2 / 2) * kt W x h a b))

/-- **Theorem 8.1, second condition.** -/
theorem thm_8_1_second (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)
    (hZab : ZabBound W x h (1 / 2))
    (hcond : Estar W x (fun a b => Real.exp (-(1 / 2 * Real.exp (-1 / 8) * kt W x h a b)))
      ≤ 0.694) :
    (0.4005 : ℝ) < (Amax 2 W : ℝ) ^ 2 * pmass 2 W x / 6 := by
  have hp := pmass_pos hdiag hx hsum
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hloss := one_sub_wF_le hdiag hx hsum hh hreg hhp ht
  rw [one_sub_LF hsum hreg hp.ne'] at hloss
  have hE : Estar W x (fun a b => ZF 2 W x h (1 / 2) (unit a + unit b)) ≤ 0.694 := by
    refine le_trans (Estar_mono (fun i => (hx i).le) hp fun a b => ?_) hcond
    refine (hZab a b).trans (le_of_eq ?_)
    congr 2; norm_num
  have hw := wF_pos hdiag (by norm_num : 1 ≤ 2) hx hsum hh ht
  have hR := RF_inf_le hdiag (by norm_num : 1 ≤ 2) hx hsum hh hhp ht
  unfold RF at hR
  have hA : (0 : ℝ) < Amax 2 W := by exact_mod_cast Amax_pos hdiag (by norm_num) hsum
  set w := wF 2 W x h (1 / 2)
  set q := 1 - w with hq
  have hq8 : q ≤ 0.694 / 8 := by
    have : q ≤ (1 / 2) ^ 2 / ((2 : ℕ).factorial : ℝ) * 0.694 := by
      refine hloss.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    norm_num [Nat.factorial] at this ⊢; linarith
  have hAp : 0 < (Amax 2 W : ℝ) ^ 2 * pmass 2 W x := by positivity
  rw [div_le_div_iff₀ hAp (by positivity)] at hR
  norm_num [Nat.factorial] at hR
  -- `2 w² / 4 ≤ 2 q A² p`
  have hw' : 1 - 0.694 / 8 ≤ w := by linarith
  have hw2 : (1 - 0.694 / 8 : ℝ) ^ 2 ≤ w ^ 2 := by
    have : (0 : ℝ) ≤ 1 - 0.694 / 8 := by norm_num
    exact pow_le_pow_left₀ this hw' 2
  have key : (1 - 0.694 / 8 : ℝ) ^ 2 ≤ 4 * q * ((Amax 2 W : ℝ) ^ 2 * pmass 2 W x) := by
    nlinarith
  have key2 : (1 - 0.694 / 8 : ℝ) ^ 2 ≤ 0.694 / 2 * ((Amax 2 W : ℝ) ^ 2 * pmass 2 W x) := by
    nlinarith
  nlinarith

end

end Papers.turan_poisson_insertion.S8
