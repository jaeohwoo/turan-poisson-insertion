/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Palm
public import Papers.turan_poisson_insertion.Loss

/-!
# Lemma 7.1 (`lem:assembled`)

For every regular triple pattern satisfying the inputs `S7Inputs` of Sections 5 and 6, and every
`T ≥ t_η`,
`1 - 2/(A²p) ≥ -C - P₀ + ∑_i π_i (I_i M_i - J_i λ_i) + (1/3) E* Φ`,
where `I_i, J_i` are the integrals over `[s, T]`.

The proof follows the paper: (3.3) gives `-R'(t) ≥ 2 t^{-3} (Δ + z V_res)` since
`(w - u)/w³ ≥ 1` and the bracket is nonnegative; Corollary 6.2 with `η = t g(t)`, the mixture of
(5.5) over the four cutoffs and the tangent inequality (7.1) bound the bracket below by an
explicit function `phiT` of `t`; integrating over `[s, T]` and using (5.2) for `1 - R(s)` gives
the claim. The paper integrates over `[s, ∞)`; for every finite `T` the same argument applies
verbatim (the integrand `2 t^{-3}(Δ + z V_res)` is nonnegative, so the range beyond `T` may be
dropped), and the certificate of §7.3 uses `T = t_max = 5/2`.
-/

namespace Papers.turan_poisson_insertion.S7

open Finset intervalIntegral MeasureTheory Set Papers.turan_poisson_insertion

public section

/-! ### The pieces of the integrand -/

/-- `4 g e^{-3t²/2 - tu}`. -/
@[expose] noncomputable def gam0 (t u : ℝ) : ℝ := 4 * gR t * Real.exp (-(3 * t ^ 2 / 2) - t * u)
/-- `4 t g e^{-3t²/2 - tu}`. -/
@[expose] noncomputable def gam1 (t u : ℝ) : ℝ :=
  4 * t * gR t * Real.exp (-(3 * t ^ 2 / 2) - t * u)
/-- `4 g² (1 + 7t²/2)`. -/
@[expose] noncomputable def alph (t : ℝ) : ℝ := 4 * gR t ^ 2 * (1 + 7 * t ^ 2 / 2)
/-- `4 g² (2t/3)`. -/
@[expose] noncomputable def bet (t : ℝ) : ℝ := 4 * gR t ^ 2 * (2 * t / 3)
/-- `4 g² t³`. -/
@[expose] noncomputable def p0f (t : ℝ) : ℝ := 4 * gR t ^ 2 * t ^ 3
/-- `4 g² (1 + 2t²)`. -/
@[expose] noncomputable def daf (t : ℝ) : ℝ := 4 * gR t ^ 2 * (1 + 2 * t ^ 2)
/-- `4 g² v_t`. -/
@[expose] noncomputable def v0f (t : ℝ) : ℝ := 4 * gR t ^ 2 * vtR t

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The lower bound for `2 t^{-3} (Δ + z V_res)` before integration. -/
@[expose] noncomputable def phiT (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) (M : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∑ i ∈ range 4, (piQ i : ℝ) * (M (dQ i) * aI i t - lamD W x h (dQ i) * bJ i t)
    + 1 / 3 * palmK W x h (fun a b c => Yf a b c * gam0 t (sig3 a b c)
        + Hf a b c * gam1 t (sig3 a b c))
    - lamF W x h * alph t - Q2F W x h * (3 * bet t) - p0f t
    + 1 / 3 * palmK W x h (fun a b c => delf a b c * daf t
        + (Sf2 a b c - (tauQ : ℝ) * delf a b c) * v0f t)

/-! ### Continuity -/

theorem v0f_eq (t : ℝ) : v0f t = 4 * gR t ^ 2 * vpolyR t := by
  unfold v0f; rw [mul_assoc, gR_sq_vtR, ← mul_assoc]

@[fun_prop] theorem continuous_v0f : Continuous v0f := by
  rw [show v0f = fun t => 4 * gR t ^ 2 * vpolyR t from funext v0f_eq]; fun_prop

theorem continuous_aI (i : ℕ) : Continuous (aI i) := by unfold aI omR upsR; fun_prop
theorem continuous_bJ (i : ℕ) : Continuous (bJ i) := by unfold bJ omR upsR; fun_prop
theorem continuous_gam0 (u : ℝ) : Continuous fun t => gam0 t u := by unfold gam0; fun_prop
theorem continuous_gam1 (u : ℝ) : Continuous fun t => gam1 t u := by unfold gam1; fun_prop
theorem continuous_alph : Continuous alph := by unfold alph; fun_prop
theorem continuous_bet : Continuous bet := by unfold bet; fun_prop
theorem continuous_p0f : Continuous p0f := by unfold p0f; fun_prop
theorem continuous_daf : Continuous daf := by unfold daf; fun_prop

theorem continuous_phiT (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) (M : ℝ → ℝ) :
    Continuous (phiT W x h M) := by
  unfold phiT
  have h1 : Continuous fun t => ∑ i ∈ range 4,
      (piQ i : ℝ) * (M (dQ i) * aI i t - lamD W x h (dQ i) * bJ i t) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_const.mul (continuous_aI i)).sub (continuous_const.mul (continuous_bJ i)))
  have h2 : Continuous fun t => palmK W x h (fun a b c => Yf a b c * gam0 t (sig3 a b c)
        + Hf a b c * gam1 t (sig3 a b c)) :=
    continuous_palmK fun a b c => (continuous_const.mul (continuous_gam0 _)).add
      (continuous_const.mul (continuous_gam1 _))
  have h3 : Continuous fun t => palmK W x h (fun a b c => delf a b c * daf t
        + (Sf2 a b c - (tauQ : ℝ) * delf a b c) * v0f t) :=
    continuous_palmK fun a b c => (continuous_const.mul continuous_daf).add
      (continuous_const.mul continuous_v0f)
  exact ((((h1.add (continuous_const.mul h2)).sub (continuous_const.mul continuous_alph)).sub
    (continuous_const.mul (continuous_const.mul continuous_bet))).sub continuous_p0f).add
    (continuous_const.mul h3)

/-! ### Integrals over `[s, T]` -/

theorem integral_cut {F : ℝ → ℝ} (hF : Continuous F) (hzero : ∀ t, (tetaQ : ℝ) ≤ t → F t = 0)
    {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, F t = ∫ t in (sQ : ℝ)..(tetaQ : ℝ), F t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (tetaQ : ℝ))
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  have : ∫ t in (tetaQ : ℝ)..T, F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact hzero t ht.1
  rw [this, add_zero]

theorem gR_zero_after {t : ℝ} (ht : (tetaQ : ℝ) ≤ t) : gR t = 0 := gR_of_ge ht

theorem integral_gam0 (u : ℝ) {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, gam0 t u = G0R u := by
  rw [integral_cut (continuous_gam0 u) (fun t ht => by simp [gam0, gR_zero_after ht]) hT]; rfl

theorem integral_gam1 (u : ℝ) {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, gam1 t u = G1R u := by
  rw [integral_cut (continuous_gam1 u) (fun t ht => by simp [gam1, gR_zero_after ht]) hT]; rfl

theorem integral_alph {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, alph t = D0R 0 := by
  rw [integral_cut continuous_alph (fun t ht => by simp [alph, gR_zero_after ht]) hT]
  unfold D0R alph; congr 1; funext t; ring

theorem integral_bet {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, bet t = D1R := by
  rw [integral_cut continuous_bet (fun t ht => by simp [bet, gR_zero_after ht]) hT]; rfl

theorem integral_p0f {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, p0f t = P0R := by
  rw [integral_cut continuous_p0f (fun t ht => by simp [p0f, gR_zero_after ht]) hT]; rfl

theorem integral_daf {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, daf t = DaR := by
  rw [integral_cut continuous_daf (fun t ht => by simp [daf, gR_zero_after ht]) hT]; rfl

theorem integral_v0f {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, v0f t = V0R := by
  rw [integral_cut continuous_v0f (fun t ht => by simp [v0f, gR_zero_after ht]) hT]; rfl

/-- `D₀(u) = D₀(0) + u D₁`. -/
theorem D0R_eq (u : ℝ) : D0R u = D0R 0 + u * D1R := by
  have e : (fun t => 4 * gR t ^ 2 * (1 + 2 * u * t / 3 + 7 * t ^ 2 / 2))
      = fun t => 4 * gR t ^ 2 * (1 + 2 * 0 * t / 3 + 7 * t ^ 2 / 2)
          + u * (4 * gR t ^ 2 * (2 * t / 3)) := by
    funext t; ring
  unfold D0R D1R
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  · exact (by fun_prop : Continuous fun t => 4 * gR t ^ 2 * (1 + 2 * 0 * t / 3 + 7 * t ^ 2 / 2))
      |>.intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t => u * (4 * gR t ^ 2 * (2 * t / 3)))
      |>.intervalIntegrable _ _

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

theorem integral_phiT (M : ℝ → ℝ) {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    ∫ t in (sQ : ℝ)..T, phiT W x h M t
      = ∑ i ∈ range 4, (piQ i : ℝ) * (M (dQ i) * IR i T - lamD W x h (dQ i) * JR i T)
        + 1 / 3 * palmK W x h (fun a b c => Yf a b c * G0R (sig3 a b c)
            + Hf a b c * G1R (sig3 a b c))
        - lamF W x h * D0R 0 - Q2F W x h * (3 * D1R) - P0R
        + 1 / 3 * palmK W x h (fun a b c => delf a b c * DaR
            + (Sf2 a b c - (tauQ : ℝ) * delf a b c) * V0R) := by
  have ii : ∀ {F : ℝ → ℝ}, Continuous F → IntervalIntegrable F volume (sQ : ℝ) T :=
    fun hF => hF.intervalIntegrable _ _
  have c1 : Continuous fun t => ∑ i ∈ range 4,
      (piQ i : ℝ) * (M (dQ i) * aI i t - lamD W x h (dQ i) * bJ i t) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_const.mul (continuous_aI i)).sub (continuous_const.mul (continuous_bJ i)))
  have c2 : Continuous fun t => palmK W x h (fun a b c => Yf a b c * gam0 t (sig3 a b c)
        + Hf a b c * gam1 t (sig3 a b c)) :=
    continuous_palmK fun a b c => (continuous_const.mul (continuous_gam0 _)).add
      (continuous_const.mul (continuous_gam1 _))
  have c3 : Continuous fun t => palmK W x h (fun a b c => delf a b c * daf t
        + (Sf2 a b c - (tauQ : ℝ) * delf a b c) * v0f t) :=
    continuous_palmK fun a b c => (continuous_const.mul continuous_daf).add
      (continuous_const.mul continuous_v0f)
  unfold phiT
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_finsetSum, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_palmK, integral_palmK, integral_alph hT, integral_bet hT, integral_p0f hT]
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
              · rfl
              · exact ii (continuous_const.mul (continuous_aI i))
              · exact ii (continuous_const.mul (continuous_bJ i))
            · congr 1
              refine palmK_congr' fun a b c => ?_
              rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
                intervalIntegral.integral_const_mul, integral_gam0 _ hT, integral_gam1 _ hT]
              · exact ii (continuous_const.mul (continuous_gam0 _))
              · exact ii (continuous_const.mul (continuous_gam1 _))
    · congr 1
      refine palmK_congr' fun a b c => ?_
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_daf hT, integral_v0f hT]
      · exact ii (continuous_const.mul continuous_daf)
      · exact ii (continuous_const.mul continuous_v0f)
  · intro a b c
    exact ii ((continuous_const.mul continuous_daf).add (continuous_const.mul continuous_v0f))
  · intro a b c
    exact ii ((continuous_const.mul (continuous_gam0 _)).add
      (continuous_const.mul (continuous_gam1 _)))
  · intro i _
    exact ii (continuous_const.mul
      ((continuous_const.mul (continuous_aI i)).sub (continuous_const.mul (continuous_bJ i))))
  · exact ii c1
  · exact ii (continuous_const.mul c2)
  · exact ii (c1.add (continuous_const.mul c2))
  · exact ii (continuous_const.mul continuous_alph)
  · exact ii ((c1.add (continuous_const.mul c2)).sub (continuous_const.mul continuous_alph))
  · exact ii (continuous_const.mul (continuous_const.mul continuous_bet))
  · exact ii (((c1.add (continuous_const.mul c2)).sub
      (continuous_const.mul continuous_alph)).sub
      (continuous_const.mul (continuous_const.mul continuous_bet)))
  · exact ii continuous_p0f
  · exact ii ((((c1.add (continuous_const.mul c2)).sub
      (continuous_const.mul continuous_alph)).sub
      (continuous_const.mul (continuous_const.mul continuous_bet))).sub continuous_p0f)
  · exact ii (continuous_const.mul c3)

end

end Papers.turan_poisson_insertion.S7
