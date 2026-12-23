/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.MergeEv

/-!
# The inputs of Section 7 from Sections 5 and 6

For a regular triple pattern with `h > 0`, `h² = p`, we prove `S7.S7Inputs W x h M` with
`M := Mmass W x h` (the mass `M(d)` of §5.3):

* `initial` is (5.2), `initial_estimate_0281`;
* `M_nonneg` and `lem_M` are Lemma 5.3, `lemma_5_3`;
* `matching` is Lemma 5.4, `lemma_5_4` (`κ = 46/5`);
* `trade` is Corollary 6.2, `S6.trade` at `τ = 0.75104`, `t_η = 0.61646`, whose two hypotheses
  are discharged by (5.1) (`Zab_le`, see `zab_S6`) and by `ev_bound`.

The same (5.1) gives the hypothesis `S8.ZabBound W x h (1/2)` of Theorem 8.1 (`zab_S8`).
-/

namespace Papers.turan_poisson_insertion.Merge

open Finset Real Papers.turan_poisson_insertion

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

section inputs

variable (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1)
  (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)

include hdiag hx hreg hh hhp in
/-- (5.1) in the notation of §6. -/
theorem zab_S6 {t : ℝ} (ht : 0 < t) (a b : X) :
    ZF 2 W x h t (unit a + unit b)
      ≤ Real.exp (-(t * Real.exp (-(t ^ 2) / 2) * S6.kk W x h a b)) := by
  have := Zab_le hdiag hx hreg hh hhp ht a b
  rw [kk_eq_kn, neg_div]
  exact this

include hdiag hx hreg hh hhp in
/-- (5.1) at `t = 1/2` in the notation of §8. -/
theorem zab_S8 : S8.ZabBound W x h (1 / 2) := by
  intro a b
  have := Zab_le hdiag hx hreg hh hhp (by norm_num : (0 : ℝ) < 1 / 2) a b
  rw [kt_eq_kn, neg_div]
  exact this

include hdiag hx hsum hreg hh hhp in
/-- (5.2) in the notation of §7. -/
theorem initial_S7 :
    1 / 3 * S7.palmK W x h (fun k₁ k₂ k₃ => S7.BR (S7.sig3 k₁ k₂ k₃)) - S7.Cc
      ≤ 1 - RF 2 W x h (S7.sQ : ℝ) := by
  have hs : ((S7.sQ : ℚ) : ℝ) = 0.0281 := by norm_num [S7.sQ]
  have hv : ((S7.vQ : ℚ) : ℝ) = 1 - (0.0281 : ℝ) ^ 2 / 2 := by
    unfold S7.vQ; push_cast; rw [hs]
  have := initial_estimate_0281 hdiag hx hsum hreg hh hhp
  rw [palmK_eq_Estar]
  unfold S7.BR S7.Cc S7.sig3
  rw [hs, hv]
  simpa only [one_div, inv_pow] using this

include hdiag hx hsum hreg hh hhp in
/-- Corollary 6.2 in the notation of §7, with all hypotheses discharged. -/
theorem trade_S7 (t : ℝ) (ht : 0 < t) (η : ℝ) (hη0 : 0 ≤ 12 * (S7.tauQ : ℝ) * η)
    (hη1 : 12 * (S7.tauQ : ℝ) * η ≤ 1) :
    2 * (1 - 8 * (S7.tauQ : ℝ) * η) * DF 2 W x h t
        + 2 * η * t ^ 2 * Real.exp (-(3 * t ^ 2 / 2))
            * S7.palmK W x h (fun k₁ k₂ k₃ =>
                (S7.Yf k₁ k₂ k₃ + t * S7.Hf k₁ k₂ k₃) * Real.exp (-(t * S7.sig3 k₁ k₂ k₃))) / 3
        - 2 * η ^ 2 * t * ((1 + 7 * t ^ 2 / 2) * S7.lamF W x h + 2 * t * S7.Q2F W x h + t ^ 3
            - S7.ThetaF W x h t)
      ≤ ΔF 2 W x h t + t / h * VresF 2 W x h t := by
  have hτ : (0 : ℝ) < (S7.tauQ : ℝ) := by rw [tau_eq]; norm_num
  have hτ1 : (S7.tauQ : ℝ) ≤ 1 := by rw [tau_eq]; norm_num
  have htη1 : (S7.tetaQ : ℝ) ≤ 1 := by rw [teta_eq]; norm_num
  have hη : 0 ≤ η := by
    by_contra hneg
    push Not at hneg
    have : 12 * (S7.tauQ : ℝ) * η < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have := S6.trade hdiag hx hsum hreg hh hhp hτ hτ1 htη1 ht (zab_S6 hdiag hx hreg hh hhp ht)
    (fun a b r _ => ev_bound hdiag hx hreg hh hhp ht a b r) hη hη1
  rw [← palmK_YH, ← lamF_eq, ← Q2F_eq, ← ThetaF_eq] at this
  linarith

include hx hh hhp in
/-- `M(d) ≥ 0`. -/
theorem Mmass_nonneg (d : ℝ) : 0 ≤ Mmass W x h d := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hp := pmass_pos' hh hhp
  have := nuI_mono (W := W) (x := x) (h := h) (d := d) hx0 hp
    (f := fun _ _ _ _ _ => 0) (g := fun r a b c e => wM W x h d r a b c e)
    fun r a b c e h1 h2 => wM_nonneg h1 h2
  have h0 : nuI W x h d (fun _ _ _ _ _ => 0) = 0 := by simp [nuI]
  rw [h0] at this
  exact this

include hdiag hx hsum hreg hh hhp in
/-- **The inputs of Section 7 from Sections 5 and 6**, with `M(d) = Mmass W x h d`. -/
theorem s7inputs : S7.S7Inputs W x h (fun d => Mmass W x h d) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  refine ⟨initial_S7 hdiag hx hsum hreg hh hhp, fun d _ _ => Mmass_nonneg hx hh hhp d,
    fun d hd _ => ?_, fun d _ _ t ht => ?_, trade_S7 hdiag hx hsum hreg hh hhp⟩
  · rw [betaD_eq_betaP, lamD_eq_lam hh hhp hx0]
    exact lemma_5_3 (hx0 := hx0) (hh := hh) (hhp := hhp) hsum hd.le
  · rw [lamD_eq_lam hh hhp hx0]
    have := lemma_5_4 (d := d) hdiag hx hreg hh hhp ht
    have hk : ((S7.kapQ : ℚ) : ℝ) = 46 / 5 := by norm_num [S7.kapQ]
    rw [hk, ← mul_assoc]
    exact this

end inputs

end

end Papers.turan_poisson_insertion.Merge
