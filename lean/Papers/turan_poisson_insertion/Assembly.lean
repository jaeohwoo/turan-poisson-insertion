/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Loss

/-!
# Section 4: thresholds, heavy and light edges, and the assembly (§4.3)

Fix `r = ℓ + 1 ≥ 3`. The thresholds (4.1) are `s_r = (4r)^{-6}` and `d_j = (4r)^{-j}`; we write
`qr ℓ = (4r)^{-1}`, so `s_r = qr⁶` and `d_j = qrʲ`. For a multiset `c` of `j ≤ r` labels,
`K_j(c) = ∫ W(c + d) dx^{⊗(r-j)}(d)` (`Kc`). A multiset of `j` labels with `2 ≤ j ≤ ℓ` is heavy
if `K_j > d_j h^{r-j}`; an edge is light if no sub-multiset of it is heavy. (Sub-multisets of
the label multiset of an edge are exactly the label multisets of its sets of coordinates.)

`assembly` is the proof of §4.3: from the conclusions of Lemma 4.1 (heavy case) and
Lemma 4.2 (light case) it derives `A^ℓ p ≥ ℓ!/(1 - ε_r)` with `ε_r = s_r^ℓ / (8 ℓ!)`.
-/

namespace Papers.turan_poisson_insertion

open Finset Filter Topology Set

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

variable (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ)

/-- `(4r)⁻¹` with `r = ℓ + 1`. -/
@[expose] noncomputable def qr : ℝ := 1 / (4 * ((ℓ : ℝ) + 1))

/-- `s_r = (4r)^{-6}`. -/
@[expose] noncomputable def sr : ℝ := qr ℓ ^ 6

/-- `ε_r = s_r^ℓ / (8 ℓ!)`. -/
@[expose] noncomputable def epsr : ℝ := sr ℓ ^ ℓ / (8 * ℓ.factorial)

/-- `K_j(c) = ∫ W(c + d) dx^{⊗(r - j)}(d)` for a multiset `c` of `j` labels. -/
@[expose] noncomputable def Kc (c : X → ℕ) : ℝ := tint x (ℓ + 1 - len c) (fun d => Wi W (c + d))

/-- A multiset of `j ∈ [2, ℓ]` labels is heavy if `K_j > d_j h^{r-j}`. -/
@[expose] def Heavy (c : X → ℕ) : Prop :=
  2 ≤ len c ∧ len c ≤ ℓ ∧ qr ℓ ^ len c * h ^ (ℓ + 1 - len c) < Kc ℓ W x c

/-- An edge is light if it has no heavy sub-multiset. -/
@[expose] def Light (e : X → ℕ) : Prop := ∀ c, c ≤ e → ¬ Heavy ℓ W x h c

open Classical in
/-- The Palm probability of light edges. -/
@[expose] noncomputable def Plight : ℝ :=
  tint x (ℓ + 1) (fun e => if W e ∧ Light ℓ W x h e then 1 else 0) / pmass ℓ W x

open Classical in
/-- The Palm probability of edges that are not light. -/
@[expose] noncomputable def Pnonlight : ℝ :=
  tint x (ℓ + 1) (fun e => if W e ∧ ¬ Light ℓ W x h e then 1 else 0) / pmass ℓ W x

variable {ℓ W x h}

theorem qr_pos : 0 < qr ℓ := by unfold qr; positivity

theorem qr_le : qr ℓ ≤ 1 / 4 := by
  unfold qr
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  linarith

theorem sr_pos : 0 < sr ℓ := by unfold sr; exact pow_pos qr_pos 6

theorem sr_le_one : sr ℓ ≤ 1 := by
  unfold sr
  exact pow_le_one₀ qr_pos.le (qr_le.trans (by norm_num))

theorem epsr_pos : 0 < epsr ℓ := by unfold epsr; have := sr_pos (ℓ := ℓ); positivity

theorem epsr_lt_one : epsr ℓ < 1 := by
  unfold epsr
  have h1 : sr ℓ ^ ℓ ≤ 1 := pow_le_one₀ sr_pos.le sr_le_one
  have h2 : (1 : ℝ) ≤ ℓ.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos ℓ)
  rw [div_lt_one (by positivity)]
  linarith

theorem Plight_add_Pnonlight (hp : 0 < pmass ℓ W x) :
    Plight ℓ W x h + Pnonlight ℓ W x h = 1 := by
  classical
  unfold Plight Pnonlight
  rw [← add_div, ← tint_add_fun, div_eq_one_iff_eq hp.ne', pmass_eq_tint]
  refine tint_congr x fun e _ => ?_
  unfold Wi
  by_cases hW : W e <;> by_cases hL : Light ℓ W x h e <;> simp [hW, hL]

/-! ### §4.3: assembly of the two cases -/

section assembly

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1) (hh : 0 < h) (hreg : Regular ℓ W x) (hhp : h ^ ℓ = pmass ℓ W x)

include hdiag hℓ hx hsum hh hreg hhp in
/-- The heavy case of §4.3: `L(s) ≥ 2ℓ s^ℓ/ℓ!` gives `R(s) ≤ 1 - ε_r`. -/
theorem RF_le_of_heavy {s : ℝ} (hs : 0 < s) (hL : 2 * ℓ * s ^ ℓ / ℓ.factorial ≤ LF ℓ W x h s) :
    RF ℓ W x h s ≤ 1 - s ^ ℓ / (8 * ℓ.factorial) := by
  have h1 := one_sub_RF_ge hdiag hℓ hx hsum hh hreg hhp hs
  have hf : (0 : ℝ) < ℓ.factorial := by positivity
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hsl : 0 < s ^ ℓ := pow_pos hs ℓ
  have e1 : 2 * ℓ * s ^ ℓ / ℓ.factorial - ℓ * s ^ ℓ / ℓ.factorial = ℓ * s ^ ℓ / ℓ.factorial := by
    ring
  have e2 : s ^ ℓ / (8 * ℓ.factorial) ≤ ℓ * s ^ ℓ / ℓ.factorial := by
    rw [div_le_div_iff₀ (by positivity) hf]
    have := mul_pos hsl hf
    nlinarith
  linarith

include hdiag hℓ hx hsum hh hreg hhp in
/-- The light case of §4.3: `D(t) ≥ t^{2ℓ}/(8 (ℓ!)²)` on `(0, s]` gives `R(s) ≤ 1 - s^ℓ/(8 ℓ!)`,
by integrating `-R'(t) ≥ ℓ! ℓ D(t) / t^{ℓ+1}` over `(0, s]`. -/
theorem RF_le_of_light {s : ℝ} (hs : 0 < s)
    (hD : ∀ t, 0 < t → t ≤ s → t ^ (2 * ℓ) / (8 * (ℓ.factorial : ℝ) ^ 2) ≤ DF ℓ W x h t) :
    RF ℓ W x h s ≤ 1 - s ^ ℓ / (8 * ℓ.factorial) := by
  set φ : ℝ → ℝ := fun t => RF ℓ W x h t + t ^ ℓ / (8 * ℓ.factorial) with hφ
  have hf : (0 : ℝ) < ℓ.factorial := by positivity
  -- derivative of `φ`
  have hderiv : ∀ t, 0 < t → t ≤ s → ∃ φ', HasDerivAt φ φ' t ∧ φ' ≤ 0 := by
    intro t ht hts
    obtain ⟨R', hR, hid, hb⟩ := lemma_3_2 hdiag hℓ hx hsum hh ht
    have hp : HasDerivAt (fun t : ℝ => t ^ ℓ / (8 * ℓ.factorial))
        ((ℓ : ℝ) * t ^ (ℓ - 1) / (8 * ℓ.factorial)) t := by
      have := (hasDerivAt_pow ℓ t).div_const (8 * (ℓ.factorial : ℝ))
      simpa using this
    refine ⟨R' + (ℓ : ℝ) * t ^ (ℓ - 1) / (8 * ℓ.factorial), hR.add hp, ?_⟩
    have hDt := hD t ht hts
    have htl : t ^ ℓ = t * t ^ (ℓ - 1) := by
      rw [← pow_succ']; congr 1; omega
    have ht2 : t ^ (2 * ℓ) = t ^ ℓ * t ^ ℓ := by rw [two_mul, pow_add]
    have htl0 : 0 < t ^ ℓ := pow_pos ht ℓ
    -- `ℓ! ℓ D / t^ℓ ≥ ℓ t^ℓ / (8 ℓ!)`
    have hlow : (ℓ : ℝ) * t ^ ℓ / (8 * ℓ.factorial)
        ≤ (ℓ.factorial : ℝ) * ℓ * DF ℓ W x h t / t ^ ℓ := by
      rw [div_le_div_iff₀ (by positivity) htl0]
      have : t ^ (2 * ℓ) / (8 * (ℓ.factorial : ℝ) ^ 2) * (8 * (ℓ.factorial : ℝ) ^ 2)
          ≤ DF ℓ W x h t * (8 * (ℓ.factorial : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hDt (by positivity)
      rw [div_mul_cancel₀ _ (by positivity), ht2] at this
      have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      nlinarith
    have hmain : (ℓ : ℝ) * t ^ ℓ / (8 * ℓ.factorial) ≤ -t * R' := le_trans hlow hb
    rw [htl] at hmain
    have e : (ℓ : ℝ) * (t * t ^ (ℓ - 1)) / (8 * ℓ.factorial)
        = t * ((ℓ : ℝ) * t ^ (ℓ - 1) / (8 * ℓ.factorial)) := by ring
    rw [e] at hmain
    nlinarith
  have hanti : AntitoneOn φ (Set.Ioc 0 s) := by
    have hd : ∀ t ∈ Set.Ioc 0 s, HasDerivAt φ (deriv φ t) t := by
      intro t ht
      obtain ⟨φ', h1, -⟩ := hderiv t ht.1 ht.2
      rw [h1.deriv]; exact h1
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 s) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun t ht => (hd t (Set.Ioo_subset_Ioc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      obtain ⟨φ', h1, hneg⟩ := hderiv t ht.1 ht.2.le
      rw [h1.deriv]; exact hneg
  -- `φ(0+) = 1`
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 (1 + 0 ^ ℓ / (8 * ℓ.factorial))) := by
    refine (tendsto_RF_zero hdiag hℓ hx hsum hreg hh hhp).add ?_
    have : Continuous fun t : ℝ => t ^ ℓ / (8 * ℓ.factorial) := by fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hℓ0 : ℓ ≠ 0 := by omega
  rw [zero_pow hℓ0, zero_div, add_zero] at hlim
  have hle : φ s ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    have : Set.Ioo (0 : ℝ) s ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hs
    filter_upwards [this] with t ht
    exact hanti ⟨ht.1, ht.2.le⟩ ⟨hs, le_rfl⟩ ht.2.le
  simp only [hφ] at hle
  linarith

include hdiag hℓ hx hsum hh hreg hhp in
/-- **§4.3, assembly.** If Lemma 4.1 holds when non-light edges have Palm probability at least
`1/4`, and Lemma 4.2 holds when light edges have Palm probability at least `3/4`, then
`A^ℓ p ≥ ℓ! / (1 - ε_r)`. -/
theorem assembly
    (hheavy : 1 / 4 ≤ Pnonlight ℓ W x h → ∀ t, 0 < t → t ≤ sr ℓ →
      2 * ℓ * t ^ ℓ / ℓ.factorial ≤ LF ℓ W x h t)
    (hlight : 3 / 4 ≤ Plight ℓ W x h → ∀ t, 0 < t → t ≤ sr ℓ →
      t ^ (2 * ℓ) / (8 * (ℓ.factorial : ℝ) ^ 2) ≤ DF ℓ W x h t) :
    (ℓ.factorial : ℝ) / (1 - epsr ℓ) ≤ (Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x := by
  have hp : 0 < pmass ℓ W x := hhp ▸ pow_pos hh ℓ
  have hs := sr_pos (ℓ := ℓ)
  have hR : RF ℓ W x h (sr ℓ) ≤ 1 - epsr ℓ := by
    unfold epsr
    by_cases hc : 1 / 4 ≤ Pnonlight ℓ W x h
    · exact RF_le_of_heavy hdiag hℓ hx hsum hh hreg hhp hs (hheavy hc _ hs le_rfl)
    · have hsum1 := Plight_add_Pnonlight (h := h) hp
      have hc' : 3 / 4 ≤ Plight ℓ W x h := by linarith
      exact RF_le_of_light hdiag hℓ hx hsum hh hreg hhp hs (hlight hc')
  have hinf := RF_inf_le hdiag hℓ hx hsum hh hhp hs
  have hA : (0 : ℝ) < (Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x := by
    have : (0 : ℝ) < Amax ℓ W := by exact_mod_cast Amax_pos hdiag hℓ hsum
    positivity
  have he := epsr_lt_one (ℓ := ℓ)
  rw [div_le_iff₀ (by linarith)]
  have := le_trans hinf hR
  rw [div_le_iff₀ hA] at this
  linarith

end assembly

end

end Papers.turan_poisson_insertion
