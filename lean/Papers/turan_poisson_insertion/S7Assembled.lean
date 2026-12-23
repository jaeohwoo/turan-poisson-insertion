/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Lemma71
public import Papers.turan_poisson_insertion.Main

/-!
# Lemma 7.1 (`lem:assembled`): the pointwise bound and the integration

`phiT_le`: for `t > 0`, Corollary 6.2 with `η = t g(t)`, the mixture of (5.5) over the cutoffs
`d_i` with weights `π_i`, and (7.1) give `phiT(t) ≤ 2 t^{-3} (Δ + z V_res)`.

`lemma_7_1`: integrating over `[s, T]` against `-R'` (Lemma 3.2) and using (5.2).
-/

namespace Papers.turan_poisson_insertion.S7

open Finset intervalIntegral MeasureTheory Set Papers.turan_poisson_insertion

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

theorem row_facts {i : ℕ} (hi : i ∈ range 4) :
    (0 : ℝ) < (dQ i : ℝ) ∧ (dQ i : ℝ) ≤ (tauQ : ℝ) ∧ (0 : ℝ) ≤ (piQ i : ℝ) := by
  rw [Finset.mem_range] at hi
  interval_cases i <;> norm_num [dQ, tauQ, piQ]

theorem sum_piQ : ∑ i ∈ range 4, (piQ i : ℝ) = 1 := by
  simp [Finset.sum_range_succ, piQ]; norm_num

theorem kc_nonneg (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) (a b : X) : 0 ≤ kc W x h a b := by
  unfold kc Kc
  exact div_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (hx c) (Wt_nonneg W _)) hh.le

theorem lamD_nonneg (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) (hp : 0 < pmass 2 W x) (d : ℝ) :
    0 ≤ lamD W x h d := by
  unfold lamD
  have : palmK W x h (fun _ _ _ => (0 : ℝ)) ≤
      palmK W x h fun k₁ k₂ k₃ => if mx3 k₁ k₂ k₃ ≤ d then sig3 k₁ k₂ k₃ else 0 := by
    refine palmK_mono (fun a b c ha hb hc => ?_) hx hh
    split_ifs
    · unfold sig3; linarith
    · rfl
  rw [palmK_const hp] at this
  linarith

/-- The mixture of (5.5) over the four cutoffs, after the tangent inequality (7.1). -/
theorem Dmix_le (hx : ∀ i, 0 < x i) (hh : 0 < h) (hp : 0 < pmass 2 W x) {M : ℝ → ℝ}
    (hin : S7Inputs W x h M) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ range 4, (piQ i : ℝ) * (t ^ 4 / 8 * Real.exp (-(7 * t ^ 2 / 3)) *
        (Real.exp (-((cQ i : ℝ) * t)) * ((1 + (cQ i : ℝ) * t) * M (dQ i)
          - (kapQ : ℝ) * t * lamD W x h (dQ i))))
      ≤ DF 2 W x h t := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  calc _ ≤ ∑ i ∈ range 4, (piQ i : ℝ) * DF 2 W x h t := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hd0, hdt, hpi⟩ := row_facts hi
        refine mul_le_mul_of_nonneg_left ?_ hpi
        refine le_trans ?_ (hin.matching _ hd0 hdt t ht)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact tangent_ineq (hin.M_nonneg _ hd0 hdt) (lamD_nonneg hx0 hh hp _) ht.le
          (by norm_num [kapQ])
    _ = DF 2 W x h t := by rw [← Finset.sum_mul, sum_piQ, one_mul]

/-- **The pointwise bound before integration**: `phiT(t) ≤ 2 t^{-3} (Δ + z V_res)`. -/
theorem phiT_le (hx : ∀ i, 0 < x i) (hh : 0 < h) (hp : 0 < pmass 2 W x) {M : ℝ → ℝ}
    (hin : S7Inputs W x h M) {t : ℝ} (ht : 0 < t) :
    phiT W x h M t ≤ 2 / t ^ 3 * (ΔF 2 W x h t + t / h * VresF 2 W x h t) := by
  set η := t * gR t with hη
  obtain ⟨h0, h1⟩ := twelve_tau_eta ht.le
  have htr := hin.trade t ht η h0 h1
  have hD := Dmix_le hx hh hp hin ht
  have hω : 0 ≤ omR t := omR_nonneg ht.le
  set P1 := palmK W x h (fun k₁ k₂ k₃ =>
    (Yf k₁ k₂ k₃ + t * Hf k₁ k₂ k₃) * Real.exp (-(t * sig3 k₁ k₂ k₃))) with hP1
  set Dm := ∑ i ∈ range 4, (piQ i : ℝ) * (t ^ 4 / 8 * Real.exp (-(7 * t ^ 2 / 3)) *
        (Real.exp (-((cQ i : ℝ) * t)) * ((1 + (cQ i : ℝ) * t) * M (dQ i)
          - (kapQ : ℝ) * t * lamD W x h (dQ i)))) with hDm
  have hA : palmK W x h (fun a b c => Yf a b c * gam0 t (sig3 a b c)
      + Hf a b c * gam1 t (sig3 a b c)) = (4 * gR t * Real.exp (-(3 * t ^ 2 / 2))) * P1 := by
    rw [hP1, ← palmK_mul_left]
    refine palmK_congr' fun a b c => ?_
    unfold gam0 gam1
    rw [show -(3 * t ^ 2 / 2) - t * sig3 a b c = -(3 * t ^ 2 / 2) + -(t * sig3 a b c) by ring,
      Real.exp_add]
    ring
  have hB : palmK W x h (fun a b c => delf a b c * daf t
      + (Sf2 a b c - (tauQ : ℝ) * delf a b c) * v0f t)
      = (4 * gR t ^ 2) * (3 * ThetaF W x h t) := by
    unfold ThetaF
    rw [show (3 : ℝ) * (1 / 3 * palmK W x h fun k₁ k₂ k₃ =>
        (1 + 2 * t ^ 2) * delf k₁ k₂ k₃ + vtR t * (Sf2 k₁ k₂ k₃ - (tauQ : ℝ) * delf k₁ k₂ k₃))
        = palmK W x h fun k₁ k₂ k₃ =>
        (1 + 2 * t ^ 2) * delf k₁ k₂ k₃ + vtR t * (Sf2 k₁ k₂ k₃ - (tauQ : ℝ) * delf k₁ k₂ k₃)
        by ring, ← palmK_mul_left]
    refine palmK_congr' fun a b c => ?_
    unfold daf v0f
    ring
  have hS : ∑ i ∈ range 4, (piQ i : ℝ) * (M (dQ i) * aI i t - lamD W x h (dQ i) * bJ i t)
      = 2 / t ^ 3 * (2 * omR t * Dm) := by
    rw [hDm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold aI bJ upsR
    rw [show -(7 * t ^ 2 / 3 + (cQ i : ℝ) * t) = -(7 * t ^ 2 / 3) + -((cQ i : ℝ) * t) by ring,
      Real.exp_add]
    field_simp
    ring
  have hid : phiT W x h M t = 2 / t ^ 3 * (2 * (1 - 8 * (tauQ : ℝ) * η) * Dm
      + 2 * η * t ^ 2 * Real.exp (-(3 * t ^ 2 / 2)) * P1 / 3
      - 2 * η ^ 2 * t * ((1 + 7 * t ^ 2 / 2) * lamF W x h + 2 * t * Q2F W x h + t ^ 3
          - ThetaF W x h t)) := by
    unfold phiT
    rw [hA, hB, hS]
    unfold alph bet p0f omR
    rw [hη]
    field_simp
    ring
  rw [hid]
  have ht3 : 0 < 2 / t ^ 3 := by positivity
  refine mul_le_mul_of_nonneg_left (le_trans ?_ htr) ht3.le
  have : 2 * (1 - 8 * (tauQ : ℝ) * η) * Dm ≤ 2 * (1 - 8 * (tauQ : ℝ) * η) * DF 2 W x h t := by
    refine mul_le_mul_of_nonneg_left hD ?_
    unfold omR at hω
    rw [hη]
    linarith
  linarith

/-- **Lemma 7.1** (`lem:assembled`), with the `t`-integrals `I_i, J_i` over `[s, T]` for any
`T ≥ t_η`. -/
theorem lemma_7_1 (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) {M : ℝ → ℝ}
    (hin : S7Inputs W x h M) {T : ℝ} (hT : (tetaQ : ℝ) ≤ T) :
    -Cc - P0R + ∑ i ∈ range 4, (piQ i : ℝ) * (IR i T * M (dQ i) - JR i T * lamD W x h (dQ i))
        + 1 / 3 * palmK W x h Phi
      ≤ 1 - 2 / ((Amax 2 W : ℝ) ^ 2 * pmass 2 W x) := by
  have hp : 0 < pmass 2 W x := pmass_pos hdiag hx hsum
  have hs : (0 : ℝ) < (sQ : ℝ) := by norm_num [sQ]
  have hsT : (sQ : ℝ) < T := lt_of_lt_of_le (by norm_num [sQ, tetaQ]) hT
  have hT0 : 0 < T := lt_trans hs hsT
  -- derivative of R on (0, ∞)
  have hRd : ∀ t, 0 < t → HasDerivAt (fun u => RF 2 W x h u) (deriv (fun u => RF 2 W x h u) t) t :=
    by
    intro t ht
    obtain ⟨R', hR, -⟩ := lemma_3_2 (ℓ := 2) hdiag (by norm_num) hx hsum hh ht
    rw [hR.deriv]; exact hR
  have hstep : ∫ t in (sQ : ℝ)..T, phiT W x h M t ≤ RF 2 W x h (sQ : ℝ) - RF 2 W x h T := by
    have := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (a := (sQ : ℝ)) (b := T)
      (g := fun t => -RF 2 W x h t) (g' := fun t => -deriv (fun u => RF 2 W x h u) t)
      (φ := phiT W x h M) hsT.le
      (fun t ht => ((hRd t (lt_of_lt_of_le hs ht.1)).neg).continuousAt.continuousWithinAt)
      (fun t ht => ((hRd t (lt_trans hs ht.1)).neg).hasDerivWithinAt)
      ((continuous_phiT W x h M).integrableOn_Icc) ?_
    · linarith
    intro t ht
    have ht0 : 0 < t := lt_trans hs ht.1
    obtain ⟨R', hR, hid, -⟩ := lemma_3_2 (ℓ := 2) hdiag (by norm_num) hx hsum hh ht0
    rw [hR.deriv]
    have hw := wF_pos (ℓ := 2) hdiag (by norm_num) hx hsum hh ht0
    have hwu := w_sub_u_ge_pow (ℓ := 2) hdiag (by norm_num) hx hsum hh ht0
    have hDD := delta_ge_D (ℓ := 2) hdiag hx hsum hh ht0
    have hV := vres_nonneg (ℓ := 2) hdiag (by norm_num) hx hsum hh ht0
    set w := wF 2 W x h t
    set u := uF 2 W x h t
    set B := ΔF 2 W x h t + t / h * VresF 2 W x h t with hBdef
    have hB : 0 ≤ B := by
      have : 0 ≤ t / h * VresF 2 W x h t := mul_nonneg (div_pos ht0 hh).le hV
      have : (0 : ℝ) ≤ 2 * DF 2 W x h t := by linarith [hDD.2]
      push_cast at hDD
      linarith [hDD.1]
    have hK : 1 ≤ (w - u) / w ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; simpa using hwu
    have hR' : -R' = 2 / t ^ 3 * B * ((w - u) / w ^ 3) := by
      have e : -R' = (-t * R') / t := by field_simp
      rw [e, hid]
      simp only [Nat.factorial]
      field_simp
      norm_num
      ring
    rw [hR']
    calc phiT W x h M t ≤ 2 / t ^ 3 * B := phiT_le hx hh hp hin ht0
      _ ≤ 2 / t ^ 3 * B * ((w - u) / w ^ 3) :=
          le_mul_of_one_le_right (by positivity) hK
  have hinf := RF_inf_le (ℓ := 2) hdiag (by norm_num) hx hsum hh hhp hT0
  have hini := hin.initial
  have hint := integral_phiT (W := W) (x := x) (h := h) M hT
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfact] at hinf
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  -- the algebra of the Palm terms
  have hPhi : palmK W x h Phi
      = palmK W x h (fun a b c => BR (sig3 a b c))
        + palmK W x h (fun a b c => Yf a b c * G0R (sig3 a b c) + Hf a b c * G1R (sig3 a b c))
        - D0R 0 * palmK W x h Yf - (3 * D1R) * palmK W x h pairf
        + palmK W x h (fun a b c => delf a b c * DaR
            + (Sf2 a b c - (tauQ : ℝ) * delf a b c) * V0R) := by
    rw [← palmK_mul_left, ← palmK_mul_left, ← palmK_add, ← palmK_sub, ← palmK_sub,
      ← palmK_add]
    refine palmK_congr' fun a b c => ?_
    unfold Phi RfR Vf
    rw [D0R_eq]
    unfold pairf Sf2 Yf
    ring
  have hlam : lamF W x h = palmK W x h Yf / 3 := rfl
  have hQ : Q2F W x h = palmK W x h pairf / 3 := rfl
  rw [hint, hlam, hQ] at hstep
  have hsum' : ∑ i ∈ range 4, (piQ i : ℝ) * (IR i T * M (dQ i) - JR i T * lamD W x h (dQ i))
      = ∑ i ∈ range 4, (piQ i : ℝ) * (M (dQ i) * IR i T - lamD W x h (dQ i) * JR i T) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hPhi, hsum']
  linarith

end

end Papers.turan_poisson_insertion.S7
