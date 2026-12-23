/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Match
public import Papers.turan_poisson_insertion.S6Trade
public import Papers.turan_poisson_insertion.S7Final
public import Papers.turan_poisson_insertion.S8Dilute

/-!
# Merging Sections 5–8: the separately defined objects agree

Sections 5, 6, 7 and 8 were formalized independently, each with its own notation for the pair
codegree and the edge Palm law. This file shows that they are the same objects:

* `kc_eq_kn`: the §7 codegree `S7.kc` equals the §5 codegree `kn` (and `S6.kk`, `S8.kt` are
  definitionally `kn`);
* `palmK_eq_Estar`: the §7 Palm average `S7.palmK φ` of a function of the three codegrees equals
  the §5 Palm expectation `Estar` of `φ(k(a,b), k(a,c), k(b,c))`; `S6.palm` is definitionally
  `Estar`;
* the §7 quantities `betaD`, `lamD`, `lamF`, `Q2F`, `ThetaF` and the §7 expectation of
  `(Y + tH) e^{-tσ}` agree with `betaP`, `lam` (§5) and `S6.lam`, `S6.Q2`, `S6.Theta` (§6) at the
  paper's parameters `τ = 0.75104`, `t_η = 0.61646`;
* the polynomial `v_t` of §6 and §7 is the same.
-/

namespace Papers.turan_poisson_insertion.Merge

open Finset Papers.turan_poisson_insertion

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

/-! ### Codegrees and Palm laws -/

omit [Fintype X] in
theorem Wt7_eq (W : (X → ℕ) → Prop) (a b c : X) : S7.Wt W ![a, b, c] = Wi3 W a b c := by
  unfold S7.Wt Wi3 Wi
  rw [cnt3]

theorem Kc_eq_Kp (a b : X) : S7.Kc W x a b = Kp W x a b := by
  unfold S7.Kc Kp
  simp_rw [Wt7_eq]

theorem kc_eq_kn (a b : X) : S7.kc W x h a b = kn W x h a b := by
  unfold S7.kc kn; rw [Kc_eq_Kp]

theorem kk_eq_kn (a b : X) : S6.kk W x h a b = kn W x h a b := rfl

theorem kt_eq_kn (a b : X) : S8.kt W x h a b = kn W x h a b := rfl

theorem palm6_eq_Estar (g : X → X → X → ℝ) : S6.palm W x g = Estar W x g := rfl

theorem palmE_eq_Estar (F : (Fin 3 → X) → ℝ) :
    S7.palmE W x F = Estar W x (fun a b c => F ![a, b, c]) := by
  unfold S7.palmE Estar
  rw [sum_fin3, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_three, Wt7_eq]
  simp

/-- The §7 Palm average of a function of the three codegrees is the §5 Palm expectation. -/
theorem palmK_eq_Estar (φ : ℝ → ℝ → ℝ → ℝ) :
    S7.palmK W x h φ
      = Estar W x (fun a b c => φ (kn W x h a b) (kn W x h a c) (kn W x h b c)) := by
  unfold S7.palmK
  rw [palmE_eq_Estar]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, kc_eq_kn]
  rfl

theorem palmK_eq_palm6 (φ : ℝ → ℝ → ℝ → ℝ) :
    S7.palmK W x h φ
      = S6.palm W x (fun a b c => φ (kn W x h a b) (kn W x h a c) (kn W x h b c)) :=
  palmK_eq_Estar φ

theorem Estar_congr_fun {f g : X → X → X → ℝ} (hfg : ∀ a b c, f a b c = g a b c) :
    Estar W x f = Estar W x g := by
  rw [show f = g from funext fun a => funext fun b => funext fun c => hfg a b c]

/-! ### Section 5 objects -/

theorem betaD_eq_betaP (d : ℝ) : S7.betaD W x h d = betaP W x h d := by
  unfold S7.betaD betaP
  rw [palmK_eq_Estar]
  refine Estar_congr_fun fun a b c => ?_
  unfold S7.mx3 kmax indR
  rw [max_assoc]

theorem lamD_eq_lam (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) (hx0 : ∀ i, 0 ≤ x i) (d : ℝ) :
    S7.lamD W x h d = lam W x h d := by
  rw [lam_third hx0 hh hhp]
  unfold S7.lamD
  rw [palmK_eq_Estar]
  congr 1
  refine Estar_congr_fun fun a b c => ?_
  unfold S7.mx3 kmax indR S7.sig3
  rw [max_assoc]
  split_ifs <;> ring

/-! ### Section 6 objects at `τ = 0.75104`, `t_η = 0.61646` -/

/-- The cap of §7 is the number `0.75104`. -/
theorem tau_eq : ((S7.tauQ : ℚ) : ℝ) = 0.75104 := by norm_num [S7.tauQ]

/-- The threshold of §7 is the number `0.61646`. -/
theorem teta_eq : ((S7.tetaQ : ℚ) : ℝ) = 0.61646 := by norm_num [S7.tetaQ]

theorem tau_eq6 : ((S7.tauQ : ℚ) : ℝ) = S6.tau0 := by rw [tau_eq]; rfl

theorem teta_eq6 : ((S7.tetaQ : ℚ) : ℝ) = S6.tEta0 := by rw [teta_eq]; rfl

/-- `v_t` of §7 equals `v_t` of §6. -/
theorem vtR_eq (t : ℝ) :
    S7.vtR t = S6.vt ((S7.tauQ : ℚ) : ℝ) ((S7.tetaQ : ℚ) : ℝ) t := by
  unfold S7.vtR S6.vt S7.vpolyR S7.utR S6.ut
  split_ifs
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  · rfl

/-- `E*[(Y + tH) e^{-tσ}]` in the two notations. -/
theorem palmK_YH (t : ℝ) :
    S7.palmK W x h (fun k₁ k₂ k₃ =>
        (S7.Yf k₁ k₂ k₃ + t * S7.Hf k₁ k₂ k₃) * Real.exp (-(t * S7.sig3 k₁ k₂ k₃)))
      = S6.palm W x (fun a b c => (S6.Ysum W x h ((S7.tauQ : ℚ) : ℝ) a b c
          + t * S6.Hsum W x h ((S7.tauQ : ℚ) : ℝ) a b c)
          * Real.exp (-(t * S6.sig W x h a b c))) := by
  rw [palmK_eq_palm6]
  rfl

theorem lamF_eq : S7.lamF W x h = S6.lam W x h ((S7.tauQ : ℚ) : ℝ) := by
  rw [S6.lam_eq]
  unfold S7.lamF
  rw [palmK_eq_palm6]
  rfl

theorem Q2F_eq : S7.Q2F W x h = S6.Q2 W x h ((S7.tauQ : ℚ) : ℝ) := by
  unfold S7.Q2F S6.Q2
  rw [palmK_eq_palm6]
  rfl

theorem ThetaF_eq (t : ℝ) :
    S7.ThetaF W x h t = S6.Theta W x h ((S7.tauQ : ℚ) : ℝ) ((S7.tetaQ : ℚ) : ℝ) t := by
  unfold S7.ThetaF S6.Theta
  rw [palmK_eq_palm6, vtR_eq]
  exact one_div_mul_eq_div 3 _

end

end Papers.turan_poisson_insertion.Merge
