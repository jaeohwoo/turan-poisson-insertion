/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Defs

/-!
# Linearity, positivity and continuity of Palm averages; elementary facts on the parameters

Since labels are finite, the Palm expectation is a finite sum with nonnegative weights, so it is
linear, monotone, commutes with interval integrals in `t`, and `E* 1 = 1` when `p > 0`.
-/

namespace Papers.turan_poisson_insertion.S7

open Finset intervalIntegral MeasureTheory Set Papers.turan_poisson_insertion

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

/-! ### Palm expectation -/

omit [Fintype X] in
theorem Wt_nonneg (W : (X → ℕ) → Prop) (y : Fin 3 → X) : 0 ≤ Wt W y := by
  unfold Wt; split_ifs <;> norm_num

theorem palmE_add (F G : (Fin 3 → X) → ℝ) :
    palmE W x (fun y => F y + G y) = palmE W x F + palmE W x G := by
  unfold palmE
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

theorem palmE_mul_left (c : ℝ) (F : (Fin 3 → X) → ℝ) :
    palmE W x (fun y => c * F y) = c * palmE W x F := by
  unfold palmE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem palmE_sub (F G : (Fin 3 → X) → ℝ) :
    palmE W x (fun y => F y - G y) = palmE W x F - palmE W x G := by
  have := palmE_add (W := W) (x := x) F (fun y => -1 * G y)
  rw [palmE_mul_left] at this
  rw [show (fun y => F y - G y) = fun y => F y + -1 * G y from funext fun y => by ring, this]
  ring

theorem palmE_congr {F G : (Fin 3 → X) → ℝ} (hFG : ∀ y, F y = G y) :
    palmE W x F = palmE W x G := by
  rw [show F = G from funext hFG]

theorem palmE_mono (hx : ∀ i, 0 ≤ x i) {F G : (Fin 3 → X) → ℝ} (hFG : ∀ y, F y ≤ G y) :
    palmE W x F ≤ palmE W x G := by
  unfold palmE
  have hp : 0 ≤ pmass 2 W x := by
    unfold pmass
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hx _) (by split_ifs <;> norm_num)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (inv_nonneg.2 hp)
  exact mul_le_mul_of_nonneg_left (hFG y)
    (mul_nonneg (Finset.prod_nonneg fun j _ => hx _) (Wt_nonneg W y))

theorem palmE_const (hp : 0 < pmass 2 W x) (c : ℝ) : palmE W x (fun _ => c) = c := by
  unfold palmE
  have : ∑ y : Fin 3 → X, (∏ j, x (y j)) * Wt W y * c = pmass 2 W x * c := by
    unfold pmass Wt
    rw [Finset.sum_mul]
  rw [this]
  field_simp

theorem continuous_palmE {F : (Fin 3 → X) → ℝ → ℝ} (hF : ∀ y, Continuous (F y)) :
    Continuous fun t => palmE W x (fun y => F y t) := by
  unfold palmE
  exact continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_const.mul (hF y))

theorem integral_palmE {a b : ℝ} {F : (Fin 3 → X) → ℝ → ℝ}
    (hF : ∀ y, IntervalIntegrable (F y) volume a b) :
    ∫ t in a..b, palmE W x (fun y => F y t) = palmE W x (fun y => ∫ t in a..b, F y t) := by
  unfold palmE
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun y _ => (hF y).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun y _ => intervalIntegral.integral_const_mul _ _

/-! ### `palmK` -/

theorem palmK_add (F G : ℝ → ℝ → ℝ → ℝ) :
    palmK W x h (fun a b c => F a b c + G a b c) = palmK W x h F + palmK W x h G :=
  palmE_add _ _

theorem palmK_sub (F G : ℝ → ℝ → ℝ → ℝ) :
    palmK W x h (fun a b c => F a b c - G a b c) = palmK W x h F - palmK W x h G :=
  palmE_sub _ _

theorem palmK_mul_left (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ) :
    palmK W x h (fun a b c' => c * F a b c') = c * palmK W x h F :=
  palmE_mul_left _ _

theorem palmK_congr {F G : ℝ → ℝ → ℝ → ℝ} (hFG : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    F a b c = G a b c) (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) :
    palmK W x h F = palmK W x h G := by
  unfold palmK
  refine palmE_congr fun y => hFG _ _ _ ?_ ?_ ?_ <;>
  · unfold kc Kc
    exact div_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (hx c) (Wt_nonneg W _)) hh.le

theorem palmK_congr' {F G : ℝ → ℝ → ℝ → ℝ} (hFG : ∀ a b c, F a b c = G a b c) :
    palmK W x h F = palmK W x h G := by
  rw [show F = G from funext fun a => funext fun b => funext fun c => hFG a b c]

theorem palmK_mono {F G : ℝ → ℝ → ℝ → ℝ} (hFG : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    F a b c ≤ G a b c) (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) :
    palmK W x h F ≤ palmK W x h G := by
  unfold palmK
  refine palmE_mono hx fun y => hFG _ _ _ ?_ ?_ ?_ <;>
  · unfold kc Kc
    exact div_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (hx c) (Wt_nonneg W _)) hh.le

theorem palmK_const (hp : 0 < pmass 2 W x) (c : ℝ) : palmK W x h (fun _ _ _ => c) = c :=
  palmE_const hp c

theorem continuous_palmK {F : ℝ → ℝ → ℝ → ℝ → ℝ} (hF : ∀ a b c, Continuous (F a b c)) :
    Continuous fun t => palmK W x h (fun a b c => F a b c t) :=
  continuous_palmE fun _ => hF _ _ _

theorem integral_palmK {a b : ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ a' b' c', IntervalIntegrable (F a' b' c') volume a b) :
    ∫ t in a..b, palmK W x h (fun a' b' c' => F a' b' c' t)
      = palmK W x h (fun a' b' c' => ∫ t in a..b, F a' b' c' t) :=
  integral_palmE fun _ => hF _ _ _

/-! ### The weight `g` and the cutoff -/

@[fun_prop] theorem continuous_gR : Continuous gR := by
  unfold gR; fun_prop

theorem gR_nonneg (t : ℝ) : 0 ≤ gR t := by
  unfold gR
  have : (0 : ℝ) ≤ (cgQ : ℝ) := by norm_num [cgQ]
  positivity

theorem gR_of_ge {t : ℝ} (ht : (tetaQ : ℝ) ≤ t) : gR t = 0 := by
  unfold gR
  rw [max_eq_right (by linarith)]
  ring

theorem gR_of_le {t : ℝ} (ht : t ≤ (tetaQ : ℝ)) : gR t = (cgQ : ℝ) * ((tetaQ : ℝ) - t) := by
  unfold gR
  rw [max_eq_left (by linarith)]

theorem gR_sq_vtR (t : ℝ) : gR t ^ 2 * vtR t = gR t ^ 2 * vpolyR t := by
  unfold vtR
  split_ifs with h
  · rfl
  · rw [gR_of_ge (le_of_lt (lt_of_not_ge h))]; ring

@[fun_prop] theorem continuous_vpolyR : Continuous vpolyR := by
  unfold vpolyR utR; fun_prop

/-- `0 ≤ 12 τ η ≤ 1` for `η = t g(t)`, `t ≥ 0` (since `3 c_g τ t_η² ≤ 1`). -/
theorem twelve_tau_eta {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 12 * (tauQ : ℝ) * (t * gR t) ∧ 12 * (tauQ : ℝ) * (t * gR t) ≤ 1 := by
  have hg := gR_nonneg t
  have htau : (0 : ℝ) < (tauQ : ℝ) := by norm_num [tauQ]
  refine ⟨by positivity, ?_⟩
  rcases le_total (tetaQ : ℝ) t with h1 | h1
  · rw [gR_of_ge h1]; norm_num
  · rw [gR_of_le h1]
    have key : t * ((tetaQ : ℝ) - t) ≤ (tetaQ : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg (t - (tetaQ : ℝ) / 2)]
    have hc : (0 : ℝ) ≤ (cgQ : ℝ) := by norm_num [cgQ]
    calc 12 * (tauQ : ℝ) * (t * ((cgQ : ℝ) * ((tetaQ : ℝ) - t)))
        = 12 * (tauQ : ℝ) * (cgQ : ℝ) * (t * ((tetaQ : ℝ) - t)) := by ring
      _ ≤ 12 * (tauQ : ℝ) * (cgQ : ℝ) * ((tetaQ : ℝ) ^ 2 / 4) := by gcongr
      _ ≤ 1 := by norm_num [tauQ, cgQ, tetaQ]

theorem omR_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ omR t := by
  have := (twelve_tau_eta ht).2
  have h0 := (twelve_tau_eta ht).1
  unfold omR
  nlinarith

/-! ### The tangent inequality (7.1) -/

/-- **(7.1)**: for `M, λ, t ≥ 0`, `M e^{-κ t λ / M} ≥ e^{-c t} ((1 + c t) M - κ t λ)`
(any real `c`; also for `M = 0`). -/
theorem tangent_ineq {M lam t c κ : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hκ : 0 ≤ κ) :
    Real.exp (-(c * t)) * ((1 + c * t) * M - κ * t * lam)
      ≤ M * Real.exp (-(κ * t * lam / M)) := by
  rcases hM.eq_or_lt with rfl | hM
  · simp only [mul_zero, zero_sub, zero_mul]
    have : 0 ≤ Real.exp (-(c * t)) * (κ * t * lam) := by positivity
    linarith
  · set a := κ * t * lam / M with ha
    have hexp : 1 + (c * t - a) ≤ Real.exp (c * t - a) := by
      have := Real.add_one_le_exp (c * t - a); linarith
    have e1 : Real.exp (-a) = Real.exp (-(c * t)) * Real.exp (c * t - a) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : (1 + c * t) * M - κ * t * lam = M * (1 + (c * t - a)) := by
      rw [ha]; field_simp; ring
    rw [e1, e2]
    have hpos : 0 < Real.exp (-(c * t)) := Real.exp_pos _
    calc Real.exp (-(c * t)) * (M * (1 + (c * t - a)))
        = M * (Real.exp (-(c * t)) * (1 + (c * t - a))) := by ring
      _ ≤ M * (Real.exp (-(c * t)) * Real.exp (c * t - a)) := by
          gcongr
      _ = M * (Real.exp (-(c * t)) * Real.exp (c * t - a)) := rfl

end

end Papers.turan_poisson_insertion.S7
