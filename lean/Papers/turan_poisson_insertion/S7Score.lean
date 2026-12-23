/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Cases
public import Papers.turan_poisson_insertion.S7Lemma71

/-!
# The one-dimensional inequality: `score > 0.04248` on `[0, ∞)³`

`score_gt`: if the kernel facts `CertFacts` hold, then the score (7.2) exceeds `ε₃ = 0.04248`
for every triple of codegrees `k₁, k₂, k₃ ≥ 0`. The three cases of §7.2 are `low_case`
(`d_{i-1} < m ≤ d_i`), `high_case` (`m > τ`, `σ < 45`) and `tail_case` (`σ ≥ 45`).
-/

namespace Papers.turan_poisson_insertion.S7

open Finset Set

public section

variable (hc : CertFacts)
include hc

/-! ### Consequences of the kernel facts -/

theorem D0R_L (u : ℝ) : D0R u = (D0L : ℝ) + u * (D1L : ℝ) := by
  rw [D0R_eq, D0R_zero, hc.hD0, D1R_eq, hc.hD1]

theorem D1R_L : D1R = (D1L : ℝ) := by rw [D1R_eq, hc.hD1]
theorem DaR_L : DaR = (DaL : ℝ) := by rw [DaR_eq, hc.hDa]
theorem V0R_L : V0R = (V0L : ℝ) := by rw [V0R_eq, hc.hV0]
theorem P0R_L : P0R = (P0L : ℝ) := by rw [P0R_eq, hc.hP0]
theorem RfR_L : RfR = (RfL : ℝ) := by
  unfold RfR RfL; rw [V0R_L hc, D1R_L hc]; push_cast; ring

theorem glob_facts : (0 : ℝ) ≤ (V0L : ℝ) ∧ (V0L : ℝ) ≤ 3 / 2 * (D1L : ℝ)
    ∧ (tauQ : ℝ) * (V0L : ℝ) ≤ (DaL : ℝ) ∧ (0 : ℝ) ≤ (D0L : ℝ) ∧ (0 : ℝ) ≤ (D1L : ℝ) := by
  have h := hc.hcheck
  simp only [checkAll, globalOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have b2 := (Rat.cast_le (K := ℝ)).2 a2
  have b3 := (Rat.cast_le (K := ℝ)).2 a3
  push_cast at b2 b3
  exact ⟨by exact_mod_cast a1, b2, b3, by exact_mod_cast a4, by exact_mod_cast a5⟩

theorem Glow_le {j : ℕ} (hj : j ≤ 1) {q : ℚ} (hq : 0 ≤ q) :
    ((GlowQ j q : ℚ) : ℝ) ≤ GjR j (q : ℝ) := by
  unfold GlowQ
  push_cast
  refine max_le (GjR_nonneg j _) ?_
  rw [pevalQ_cast]
  have hcs : leList (csL j) (csExact j) = true := by
    interval_cases j
    · simpa [csL] using hc.hcs0
    · simpa [csL] using hc.hcs1
  exact GjR_ge_csL hc.hF hcs (by exact_mod_cast hq)

omit hc in
theorem Glow_nonneg (j : ℕ) (q : ℚ) : (0 : ℝ) ≤ ((GlowQ j q : ℚ) : ℝ) := by
  unfold GlowQ; push_cast; exact le_max_left _ _

/-- `Γ_j(σ) ≥ Γ_j(h) ≥` the certified bound at `h`, for `0 ≤ σ ≤ h`. -/
theorem G_lower {j : ℕ} (hj : j ≤ 1) {h : ℚ} {σ : ℝ} (hσ : 0 ≤ σ) (hσh : σ ≤ (h : ℝ)) :
    ((GlowQ j h : ℚ) : ℝ) ≤ GjR j σ := by
  have h0 : (0 : ℚ) ≤ h := by exact_mod_cast hσ.trans hσh
  exact (Glow_le hc hj h0).trans (GjR_anti j hσh)

omit hc in
theorem B_lower {l : ℚ} {σ : ℝ} (hl0 : 0 ≤ l) (hl : (l : ℝ) ≤ σ) :
    ((BlowQ l : ℚ) : ℝ) ≤ BR σ :=
  (BlowQ_le hl0).trans (BR_mono hl)

omit hc

theorem dQ_le_tau {i : ℕ} (hi : i ≤ 3) : (dQ i : ℝ) ≤ (tauQ : ℝ) := by
  interval_cases i <;> norm_num [dQ, tauQ]

theorem rowTR_sum_zero {mx z : ℝ} (hm : (tauQ : ℝ) < mx) :
    ∑ i ∈ range 4, (if mx ≤ (dQ i : ℝ) then rowTR i z else 0) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have := dQ_le_tau (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have : ¬ mx ≤ (dQ i : ℝ) := by intro h; linarith
  simp [this]

theorem ind_sum_low {i : ℕ} (hi : i ≤ 3) {mx : ℝ} (hm : mx ≤ (dQ i : ℝ))
    (hlo : i = 0 ∨ (dQ (i - 1) : ℝ) < mx) (z : ℝ) :
    ∑ j ∈ range 4, (if mx ≤ (dQ j : ℝ) then rowTR j z else 0) = tailR i z := by
  have e0 : (dQ 0 : ℝ) = 28346 / 100000 := by norm_num [dQ]
  have e1 : (dQ 1 : ℝ) = 47499 / 100000 := by norm_num [dQ]
  have e2 : (dQ 2 : ℝ) = 65957 / 100000 := by norm_num [dQ]
  have e3 : (dQ 3 : ℝ) = 75104 / 100000 := by norm_num [dQ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tailR, e0, e1, e2, e3]
  interval_cases i
  · rw [e0] at hm
    have a1 : mx ≤ 47499 / 100000 := by linarith
    have a2 : mx ≤ 65957 / 100000 := by linarith
    have a3 : mx ≤ 75104 / 100000 := by linarith
    simp [hm, a1, a2, a3]
  · rw [e1] at hm
    have hlo' : (28346 / 100000 : ℝ) < mx := by simpa [e0] using hlo
    have a0 : ¬ mx ≤ 28346 / 100000 := not_le.2 hlo'
    have a2 : mx ≤ 65957 / 100000 := by linarith
    have a3 : mx ≤ 75104 / 100000 := by linarith
    simp [hm, a0, a2, a3]
  · rw [e2] at hm
    have hlo' : (47499 / 100000 : ℝ) < mx := by simpa [e1] using hlo
    have a0 : ¬ mx ≤ 28346 / 100000 := by intro h; linarith
    have a1 : ¬ mx ≤ 47499 / 100000 := not_le.2 hlo'
    have a3 : mx ≤ 75104 / 100000 := by linarith
    simp [hm, a0, a1, a3]
  · rw [e3] at hm
    have hlo' : (65957 / 100000 : ℝ) < mx := by simpa [e2] using hlo
    have a0 : ¬ mx ≤ 28346 / 100000 := by intro h; linarith
    have a1 : ¬ mx ≤ 47499 / 100000 := by intro h; linarith
    have a2 : ¬ mx ≤ 65957 / 100000 := not_le.2 hlo'
    simp [hm, a0, a1, a2]

include hc

/-! ### The region `d_{i-1} < m ≤ d_i` -/

theorem low_case {i n : ℕ} (hi : i ≤ 3) (hn : n ≤ 2) {l h : ℚ} (hok : lowOK i n l h = true)
    {k₁ k₂ k₃ : ℝ} (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃)
    (hm : mx3 k₁ k₂ k₃ ≤ (dQ i : ℝ)) (hlo : i = 0 ∨ (dQ (i - 1) : ℝ) < mx3 k₁ k₂ k₃)
    (hl : (l : ℝ) ≤ sig3 k₁ k₂ k₃) (hh : sig3 k₁ k₂ k₃ ≤ (h : ℝ)) :
    (epsQ : ℝ) < scoreR k₁ k₂ k₃ := by
  unfold lowOK lowCore at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hl0, hnl⟩, hhn⟩, -⟩, hbern⟩ := hok
  set g0 := GlowQ 0 h with hg0
  set g1 := GlowQ 1 h with hg1
  set B := BlowQ l with hB
  set σ := sig3 k₁ k₂ k₃ with hσdef
  have hmτ : mx3 k₁ k₂ k₃ ≤ (tauQ : ℝ) := hm.trans (dQ_le_tau hi)
  have hσ0 : 0 ≤ σ := sig_nonneg h₁ h₂ h₃
  obtain ⟨gV0, -, -, -, -⟩ := glob_facts hc
  -- the score in this region
  have hscore : scoreR k₁ k₂ k₃ = (baseQ : ℝ) + Phi k₁ k₂ k₃ / 3 + tailR i σ := by
    unfold scoreR; rw [ind_sum_low hi hm hlo]
  set S2 := k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 with hS2
  have hPhi : Phi k₁ k₂ k₃ = BR σ + σ * (G0R σ - ((D0L : ℝ) + σ * (D1L : ℝ)))
      + G1R σ * (σ ^ 2 - S2) + (V0L : ℝ) * σ ^ 2 / 3 + (RfL : ℝ) * (S2 - σ ^ 2 / 3) := by
    unfold Phi
    rw [Yf_low hmτ, Hf_low hmτ, Vf_low hmτ, delf_low hmτ h₁ h₂ h₃, D0R_L hc, V0R_L hc,
      RfR_L hc]
    ring
  -- lower bounds for the analytic terms
  have hBl : (B : ℝ) ≤ BR σ := B_lower hl0 hl
  have hG0 : (g0 : ℝ) ≤ G0R σ := by rw [G0R_eq]; exact G_lower hc (by norm_num) hσ0 hh
  have hG1 : (g1 : ℝ) ≤ G1R σ := by rw [G1R_eq]; exact G_lower hc (by norm_num) hσ0 hh
  have hH : 0 ≤ σ ^ 2 - S2 := sub_nonneg.2 (sumsq_le_sq h₁ h₂ h₃)
  have p1 : σ * (g0 : ℝ) ≤ σ * G0R σ := mul_le_mul_of_nonneg_left hG0 hσ0
  have p2 : (g1 : ℝ) * (σ ^ 2 - S2) ≤ G1R σ * (σ ^ 2 - S2) := mul_le_mul_of_nonneg_right hG1 hH
  have hu : ((RfL : ℝ) - (g1 : ℝ)) * (uR n (dQ i) g1 σ) ≤ ((RfL : ℝ) - (g1 : ℝ)) * S2 := by
    unfold uR
    split_ifs with hg
    · have : (g1 : ℝ) ≤ (RfL : ℝ) := by exact_mod_cast hg
      exact mul_le_mul_of_nonneg_left (sumsq_ge) (by linarith)
    · have : (RfL : ℝ) < (g1 : ℝ) := by exact_mod_cast not_le.1 hg
      obtain ⟨a, b, c⟩ := mx3_le_iff.1 hm
      have hcell := sumsq_le_cell h₁ h₂ h₃ hn a b c
        (le_trans (by exact_mod_cast hnl) hl) (le_trans hh (by exact_mod_cast hhn))
      exact mul_le_mul_of_nonpos_left hcell (by linarith)
  have hlow : lowPR i n g0 g1 B σ ≤ scoreR k₁ k₂ k₃ := by
    rw [hscore, hPhi]
    unfold lowPR
    nlinarith
  -- the Bernstein bound
  have hq : ∀ w, lowPR i n g0 g1 B w = lowPR i n g0 g1 B 0
      + (lowPR i n g0 g1 B 1 - lowPR i n g0 g1 B (-1)) / 2 * w
      + ((lowPR i n g0 g1 B 1 + lowPR i n g0 g1 B (-1)) / 2 - lowPR i n g0 g1 B 0) * w ^ 2 := by
    intro w
    unfold lowPR tailR rowTR uR
    split_ifs <;> ring
  have hb := bern_quad hq hl hh
  have hbern' : (epsQ : ℝ) < ((bern3 (lowPQ i n g0 g1 B l) (lowPQ i n g0 g1 B ((l + h) / 2))
      (lowPQ i n g0 g1 B h) : ℚ) : ℝ) := by exact_mod_cast hbern
  unfold bern3 at hbern'
  push_cast [lowPQ_cast] at hbern'
  linarith

/-! ### The region `m > τ`, `σ < 45` -/

theorem high_case {l h : ℚ} (hok : highOK l h = true) {k₁ k₂ k₃ : ℝ} (h₁ : 0 ≤ k₁)
    (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃) (hm : (tauQ : ℝ) < mx3 k₁ k₂ k₃)
    (hl : (l : ℝ) ≤ sig3 k₁ k₂ k₃) (hh : sig3 k₁ k₂ k₃ ≤ (h : ℝ)) :
    (epsQ : ℝ) < scoreR k₁ k₂ k₃ := by
  unfold highOK highCore at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hl0, -⟩, hyl⟩, hmin⟩ := hok
  set g0 := GlowQ 0 h with hg0
  set g1 := GlowQ 1 h with hg1
  set B := BlowQ l with hB
  set σ := sig3 k₁ k₂ k₃ with hσdef
  set Y := Yf k₁ k₂ k₃ with hYdef
  obtain ⟨gV0, gV1, gDa, -, -⟩ := glob_facts hc
  have ht := tau_pos
  have hσ0 : 0 ≤ σ := sig_nonneg h₁ h₂ h₃
  have hYτ : (tauQ : ℝ) ≤ Y := Yf_high h₁ h₂ h₃ hm
  have hYσ : Y ≤ σ := Yf_le_sig
  have hY3 : Y ≤ 3 * (tauQ : ℝ) := Yf_le_three_tau
  set yp : ℚ := min h (3 * tauQ) with hyp
  have hypR : ((yp : ℚ) : ℝ) = min (h : ℝ) (3 * (tauQ : ℝ)) := by rw [hyp]; push_cast; rfl
  have hYyp : Y ≤ (yp : ℝ) := by rw [hypR]; exact le_min (hYσ.trans hh) hY3
  have hw : 0 < (tauQ : ℝ) + (l : ℝ) - (yp : ℝ) := by
    have : ((yp - l : ℚ) : ℝ) < (tauQ : ℝ) := by exact_mod_cast hyl
    push_cast at this; linarith
  have hl0' : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl0
  -- the score in this region
  have hscore : scoreR k₁ k₂ k₃ = (baseQ : ℝ) + Phi k₁ k₂ k₃ / 3 := by
    unfold scoreR; rw [rowTR_sum_zero hm, add_zero]
  have hPhi : Phi k₁ k₂ k₃ = BR σ + Y * (G0R σ - ((D0L : ℝ) + Y * (D1L : ℝ)))
      + G1R σ * Hf k₁ k₂ k₃ + ((DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ)) * delf k₁ k₂ k₃
      + (V0L : ℝ) * Y ^ 2 / 3 + (RfL : ℝ) * Vf k₁ k₂ k₃ := by
    unfold Phi; rw [D0R_L hc, DaR_L hc, V0R_L hc, RfR_L hc]
  have hBl : (B : ℝ) ≤ BR σ := B_lower hl0 hl
  have hG0 : (g0 : ℝ) ≤ G0R σ := by rw [G0R_eq]; exact G_lower hc (by norm_num) hσ0 hh
  have hG1 : (g1 : ℝ) ≤ G1R σ := by rw [G1R_eq]; exact G_lower hc (by norm_num) hσ0 hh
  have hg1 : (0 : ℝ) ≤ (g1 : ℝ) := Glow_nonneg 1 h
  have hY0 : 0 ≤ Y := Yf_nonneg h₁ h₂ h₃
  have hH0 : 0 ≤ Hf k₁ k₂ k₃ := Hf_nonneg h₁ h₂ h₃
  have hHge : (l : ℝ) * (Y - (tauQ : ℝ)) ≤ Hf k₁ k₂ k₃ :=
    le_trans (mul_le_mul_of_nonneg_right hl (by linarith)) (Hf_ge h₁ h₂ h₃)
  have p1 : Y * (g0 : ℝ) ≤ Y * G0R σ := mul_le_mul_of_nonneg_left hG0 hY0
  have p2 : (g1 : ℝ) * Hf k₁ k₂ k₃ ≤ G1R σ * Hf k₁ k₂ k₃ := mul_le_mul_of_nonneg_right hG1 hH0
  have p3 : (g1 : ℝ) * ((l : ℝ) * (Y - (tauQ : ℝ))) ≤ (g1 : ℝ) * Hf k₁ k₂ k₃ :=
    mul_le_mul_of_nonneg_left hHge hg1
  have hRf : (0 : ℝ) ≤ (RfL : ℝ) := by unfold RfL; push_cast; linarith
  have p4 : (RfL : ℝ) * ((3 * (tauQ : ℝ) - Y) ^ 2 / 6) ≤ (RfL : ℝ) * Vf k₁ k₂ k₃ :=
    mul_le_mul_of_nonneg_left (Vf_high hm) hRf
  have hK : (0 : ℝ) ≤ (DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ) := by linarith
  have hdel : (tauQ : ℝ) * ((l : ℝ) - Y) / ((tauQ : ℝ) + ((l : ℝ) - Y)) ≤ delf k₁ k₂ k₃ :=
    le_trans (phi_mono (by linarith) (by linarith)) (delf_ge h₁ h₂ h₃)
  have p5 : ((DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ))
        * ((tauQ : ℝ) * ((l : ℝ) - Y) / ((tauQ : ℝ) + ((l : ℝ) - Y)))
      ≤ ((DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ)) * delf k₁ k₂ k₃ :=
    mul_le_mul_of_nonneg_left hdel hK
  have hlow : highQR l g0 g1 B Y + highRR l Y ≤ scoreR k₁ k₂ k₃ := by
    rw [hscore, hPhi]
    unfold highQR highRR
    rw [show (tauQ : ℝ) + (l : ℝ) - Y = (tauQ : ℝ) + ((l : ℝ) - Y) by ring]
    nlinarith
  -- concavity in `Y`
  have hq : ∀ w, highQR l g0 g1 B w = highQR l g0 g1 B 0
      + (highQR l g0 g1 B 1 - highQR l g0 g1 B (-1)) / 2 * w
      + ((highQR l g0 g1 B 1 + highQR l g0 g1 B (-1)) / 2 - highQR l g0 g1 B 0) * w ^ 2 := by
    intro w; unfold highQR; ring
  have hC : (highQR l g0 g1 B 1 + highQR l g0 g1 B (-1)) / 2 - highQR l g0 g1 B 0 ≤ 0 := by
    have e : (highQR l g0 g1 B 1 + highQR l g0 g1 B (-1)) / 2 - highQR l g0 g1 B 0
        = (-(D1L : ℝ) + (V0L : ℝ) / 3 + (RfL : ℝ) / 6) / 3 := by unfold highQR; ring
    rw [e]; unfold RfL; push_cast; linarith
  have hc' := conc_min hq hC (K := ((DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ)) / 3) (by linarith) ht
    hYτ hYyp hw
  have hmin' : (epsQ : ℝ) < ((min (highQq l g0 g1 B tauQ + highRq l tauQ)
      (highQq l g0 g1 B yp + highRq l yp) : ℚ) : ℝ) := by exact_mod_cast hmin
  push_cast [highQq_cast, highRq_cast] at hmin'
  unfold highRR at hmin' hlow
  linarith

/-! ### The region `σ ≥ 45` -/

theorem tail_case {k₁ k₂ k₃ : ℝ} (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃)
    (hσ : 45 ≤ sig3 k₁ k₂ k₃) : (epsQ : ℝ) < scoreR k₁ k₂ k₃ := by
  have htail : (epsQ : ℝ) < ((baseQ + (BlowQ 45 - 3 * tauQ * (D0L + 3 * tauQ * D1L)) / 3 : ℚ)
      : ℝ) := by
    have h := hc.hcheck
    simp only [checkAll, tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.1.1.1.2
  push_cast at htail
  obtain ⟨gV0, gV1, gDa, gD0, gD1⟩ := glob_facts hc
  set σ := sig3 k₁ k₂ k₃ with hσdef
  set Y := Yf k₁ k₂ k₃ with hYdef
  have ht := tau_pos
  have hm : (tauQ : ℝ) < mx3 k₁ k₂ k₃ := by
    obtain ⟨a, b, c⟩ := le_mx3 (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
    have : (tauQ : ℝ) < 1 := by norm_num [tauQ]
    unfold sig3 at hσdef; linarith
  have hscore : scoreR k₁ k₂ k₃ = (baseQ : ℝ) + Phi k₁ k₂ k₃ / 3 := by
    unfold scoreR; rw [rowTR_sum_zero hm, add_zero]
  have hPhi : Phi k₁ k₂ k₃ = BR σ + Y * (G0R σ - ((D0L : ℝ) + Y * (D1L : ℝ)))
      + G1R σ * Hf k₁ k₂ k₃ + ((DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ)) * delf k₁ k₂ k₃
      + (V0L : ℝ) * Y ^ 2 / 3 + (RfL : ℝ) * Vf k₁ k₂ k₃ := by
    unfold Phi; rw [D0R_L hc, DaR_L hc, V0R_L hc, RfR_L hc]
  have hB : ((BlowQ 45 : ℚ) : ℝ) ≤ BR σ := B_lower (by norm_num) (by push_cast; linarith)
  have hY0 : 0 ≤ Y := Yf_nonneg h₁ h₂ h₃
  have hY3 : Y ≤ 3 * (tauQ : ℝ) := Yf_le_three_tau
  have q1 : 0 ≤ Y * G0R σ := mul_nonneg hY0 (by rw [G0R_eq]; exact GjR_nonneg 0 _)
  have q2 : 0 ≤ G1R σ * Hf k₁ k₂ k₃ :=
    mul_nonneg (by rw [G1R_eq]; exact GjR_nonneg 1 _) (Hf_nonneg h₁ h₂ h₃)
  have q3 : 0 ≤ ((DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ)) * delf k₁ k₂ k₃ :=
    mul_nonneg (by linarith) (delf_nonneg h₁ h₂ h₃)
  have q4 : 0 ≤ (V0L : ℝ) * Y ^ 2 / 3 := by positivity
  have hRf : (0 : ℝ) ≤ (RfL : ℝ) := by unfold RfL; push_cast; linarith
  have q5 : 0 ≤ (RfL : ℝ) * Vf k₁ k₂ k₃ := mul_nonneg hRf Vf_nonneg
  have q6 : Y * ((D0L : ℝ) + Y * (D1L : ℝ))
      ≤ 3 * (tauQ : ℝ) * ((D0L : ℝ) + 3 * (tauQ : ℝ) * (D1L : ℝ)) := by
    have : Y * Y ≤ 3 * (tauQ : ℝ) * (3 * (tauQ : ℝ)) := mul_le_mul hY3 hY3 hY0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hY3 gD0, mul_le_mul_of_nonneg_right this gD1]
  rw [hscore, hPhi]
  nlinarith

/-! ### All regions -/

theorem low_row {i : ℕ} (hi : i ≤ 3) (hrow : rowOK i = true) {k₁ k₂ k₃ : ℝ} (h₁ : 0 ≤ k₁)
    (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃) (hm : mx3 k₁ k₂ k₃ ≤ (dQ i : ℝ))
    (hlo : i = 0 ∨ (dQ (i - 1) : ℝ) < mx3 k₁ k₂ k₃) : (epsQ : ℝ) < scoreR k₁ k₂ k₃ := by
  unfold rowOK at hrow
  simp only [Bool.and_eq_true] at hrow
  obtain ⟨⟨r0, r1⟩, r2⟩ := hrow
  have key : ∀ n : ℕ, n ≤ 2 → ∀ l h : ℚ, bisect (lowOK i n) 22 l h = true →
      ∀ z : ℝ, (l : ℝ) ≤ z → z ≤ (h : ℝ) → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        mx3 a b c ≤ (dQ i : ℝ) → (i = 0 ∨ (dQ (i - 1) : ℝ) < mx3 a b c) → sig3 a b c = z →
        (epsQ : ℝ) < scoreR a b c := by
    intro n hn
    refine bisect_sound (P := fun z => ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        mx3 a b c ≤ (dQ i : ℝ) → (i = 0 ∨ (dQ (i - 1) : ℝ) < mx3 a b c) → sig3 a b c = z →
        (epsQ : ℝ) < scoreR a b c) ?_ 22
    intro l h hok z hl hz a b c ha hb hc' hma hloa hs
    exact low_case hc hi hn hok ha hb hc' hma hloa (hs ▸ hl) (hs ▸ hz)
  obtain ⟨a1, a2, a3⟩ := le_mx3 (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
  have hσlo : ((loQ i : ℚ) : ℝ) ≤ sig3 k₁ k₂ k₃ := by
    unfold loQ sig3
    rcases hlo with h0 | h0
    · simp only [h0, ↓reduceIte, Rat.cast_zero]; linarith
    · have hi0 : i ≠ 0 := by
        intro hi0; subst hi0
        simp only [Nat.zero_sub] at h0
        linarith
      simp only [hi0, ↓reduceIte]
      have : mx3 k₁ k₂ k₃ ≤ k₁ + k₂ + k₃ := by
        unfold mx3; refine max_le (by linarith) (max_le (by linarith) (by linarith))
      linarith
  have hσ3 : sig3 k₁ k₂ k₃ ≤ 3 * (dQ i : ℝ) := by
    obtain ⟨b1, b2, b3⟩ := mx3_le_iff.1 hm
    unfold sig3; linarith
  rcases le_total (sig3 k₁ k₂ k₃) (dQ i : ℝ) with c1 | c1
  · exact key 0 (by norm_num) _ _ r0 _ hσlo c1 _ _ _ h₁ h₂ h₃ hm hlo rfl
  rcases le_total (sig3 k₁ k₂ k₃) ((2 * dQ i : ℚ) : ℝ) with c2 | c2
  · exact key 1 (by norm_num) _ _ r1 _ c1 c2 _ _ _ h₁ h₂ h₃ hm hlo rfl
  · exact key 2 (by norm_num) _ _ r2 _ c2 (by push_cast; linarith) _ _ _ h₁ h₂ h₃ hm hlo rfl

/-- **The one-dimensional inequality of §7.2**: given the kernel facts, the score (7.2) exceeds
`ε₃ = 0.04248` at every `(k₁, k₂, k₃) ∈ [0, ∞)³`. -/
theorem score_gt {k₁ k₂ k₃ : ℝ} (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃) :
    (epsQ : ℝ) < scoreR k₁ k₂ k₃ := by
  have h := hc.hcheck
  simp only [checkAll, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, r0⟩, r1⟩, r2⟩, r3⟩, rh⟩ := h
  by_cases hσ : 45 ≤ sig3 k₁ k₂ k₃
  · exact tail_case hc h₁ h₂ h₃ hσ
  push Not at hσ
  obtain ⟨a1, a2, a3⟩ := le_mx3 (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
  by_cases hτ : (tauQ : ℝ) < mx3 k₁ k₂ k₃
  · have hb := bisect_sound (P := fun z => ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        (tauQ : ℝ) < mx3 a b c → sig3 a b c = z → (epsQ : ℝ) < scoreR a b c)
      (fun l h hok z hl hz a b c ha hb hc' hma hs =>
        high_case hc hok ha hb hc' hma (hs ▸ hl) (hs ▸ hz)) 22 _ _ rh
    have hmσ : mx3 k₁ k₂ k₃ ≤ sig3 k₁ k₂ k₃ := by
      unfold mx3 sig3; refine max_le (by linarith) (max_le (by linarith) (by linarith))
    exact hb (sig3 k₁ k₂ k₃) (by linarith) (by push_cast; linarith) _ _ _ h₁ h₂ h₃ hτ rfl
  push Not at hτ
  have e0 : (dQ 0 : ℝ) = 28346 / 100000 := by norm_num [dQ]
  have e1 : (dQ 1 : ℝ) = 47499 / 100000 := by norm_num [dQ]
  have e2 : (dQ 2 : ℝ) = 65957 / 100000 := by norm_num [dQ]
  have e3 : (dQ 3 : ℝ) = (tauQ : ℝ) := by norm_num [dQ, tauQ]
  by_cases c0 : mx3 k₁ k₂ k₃ ≤ (dQ 0 : ℝ)
  · exact low_row hc (by norm_num) r0 h₁ h₂ h₃ c0 (Or.inl rfl)
  by_cases c1 : mx3 k₁ k₂ k₃ ≤ (dQ 1 : ℝ)
  · exact low_row hc (by norm_num) r1 h₁ h₂ h₃ c1 (Or.inr (not_le.1 c0))
  by_cases c2 : mx3 k₁ k₂ k₃ ≤ (dQ 2 : ℝ)
  · exact low_row hc (by norm_num) r2 h₁ h₂ h₃ c2 (Or.inr (not_le.1 c1))
  · exact low_row hc (by norm_num) r3 h₁ h₂ h₃ (by rw [e3]; exact hτ) (Or.inr (not_le.1 c2))

end

end Papers.turan_poisson_insertion.S7
