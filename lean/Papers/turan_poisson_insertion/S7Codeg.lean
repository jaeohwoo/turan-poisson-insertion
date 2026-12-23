/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Defs

/-!
# Inequalities for the capped codegree functions (§7.2)

For three codegrees `k₁, k₂, k₃ ≥ 0` with capped values `f_i = min{k_i, τ}`:

* if `m ≤ τ`: `Y = σ`, `δ = 0`, `H = σ² - ∑ k_i²`, `V_f = ∑ k_i² - σ²/3`;
* always: `0 ≤ Y ≤ min{σ, 3τ}`, `H ≥ 0`, `V_f ≥ 0`, `δ ≥ 0`;
* if `m > τ`: `Y ≥ τ`, `H ≥ σ (Y - τ)`, `V_f ≥ (3τ - Y)²/6`, `δ ≥ τ x/(τ + x)` with
  `x = σ - Y` (subadditivity of `x ↦ τ x/(τ + x)`);
* `∑ k_i² ≥ σ²/3`, and `∑ k_i² ≤ n d² + (σ - n d)²` if `k_i ≤ d` and `n d ≤ σ ≤ (n+1) d`,
  `n ≤ 2`.
-/

namespace Papers.turan_poisson_insertion.S7

public section

theorem tau_pos : (0 : ℝ) < (tauQ : ℝ) := by norm_num [tauQ]

theorem fcap_of_le {k : ℝ} (hk : k ≤ (tauQ : ℝ)) : fcap k = k := min_eq_left hk

theorem fcap_of_ge {k : ℝ} (hk : (tauQ : ℝ) ≤ k) : fcap k = (tauQ : ℝ) := min_eq_right hk

theorem fcap_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ fcap k := le_min hk tau_pos.le

theorem fcap_le_tau (k : ℝ) : fcap k ≤ (tauQ : ℝ) := min_le_right _ _

theorem fcap_le (k : ℝ) : fcap k ≤ k := min_le_left _ _

/-- The term `f - f²/k` equals `φ(k - f)` with `φ(x) = τ x/(τ + x)`. -/
theorem del_term {k : ℝ} (hk : 0 ≤ k) :
    fcap k - fcap k ^ 2 / k
      = (tauQ : ℝ) * (k - fcap k) / ((tauQ : ℝ) + (k - fcap k)) := by
  have ht := tau_pos
  rcases le_total k (tauQ : ℝ) with h | h
  · rw [fcap_of_le h]
    rcases hk.eq_or_lt with rfl | hk'
    · simp
    · field_simp; ring
  · rw [fcap_of_ge h]
    have hk' : 0 < k := lt_of_lt_of_le ht h
    rw [show (tauQ : ℝ) + (k - (tauQ : ℝ)) = k by ring]
    field_simp

theorem phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (tauQ : ℝ) * x / ((tauQ : ℝ) + x) := by
  have := tau_pos; positivity

theorem phi_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (tauQ : ℝ) * (a + b) / ((tauQ : ℝ) + (a + b))
      ≤ (tauQ : ℝ) * a / ((tauQ : ℝ) + a) + (tauQ : ℝ) * b / ((tauQ : ℝ) + b) := by
  have ht := tau_pos
  have h1 : (tauQ : ℝ) * a / ((tauQ : ℝ) + (a + b)) ≤ (tauQ : ℝ) * a / ((tauQ : ℝ) + a) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : (tauQ : ℝ) * b / ((tauQ : ℝ) + (a + b)) ≤ (tauQ : ℝ) * b / ((tauQ : ℝ) + b) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have e : (tauQ : ℝ) * (a + b) / ((tauQ : ℝ) + (a + b))
      = (tauQ : ℝ) * a / ((tauQ : ℝ) + (a + b)) + (tauQ : ℝ) * b / ((tauQ : ℝ) + (a + b)) := by
    rw [← add_div]; ring
  linarith

theorem phi_mono {x x' : ℝ} (hx : 0 < (tauQ : ℝ) + x) (hxx : x ≤ x') :
    (tauQ : ℝ) * x / ((tauQ : ℝ) + x) ≤ (tauQ : ℝ) * x' / ((tauQ : ℝ) + x') := by
  have ht := tau_pos
  have hx' : 0 < (tauQ : ℝ) + x' := by linarith
  rw [div_le_div_iff₀ hx hx']
  nlinarith [mul_nonneg (mul_nonneg ht.le ht.le) (sub_nonneg.2 hxx)]

variable {k₁ k₂ k₃ : ℝ}

theorem mx3_le_iff {d : ℝ} : mx3 k₁ k₂ k₃ ≤ d ↔ k₁ ≤ d ∧ k₂ ≤ d ∧ k₃ ≤ d := by
  unfold mx3; simp [max_le_iff]

theorem lt_mx3_iff {d : ℝ} : d < mx3 k₁ k₂ k₃ ↔ d < k₁ ∨ d < k₂ ∨ d < k₃ := by
  unfold mx3; simp [lt_max_iff]

theorem le_mx3 : k₁ ≤ mx3 k₁ k₂ k₃ ∧ k₂ ≤ mx3 k₁ k₂ k₃ ∧ k₃ ≤ mx3 k₁ k₂ k₃ := by
  unfold mx3
  exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-! ### General bounds -/

section general

variable (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃)
include h₁ h₂ h₃

theorem Yf_nonneg : 0 ≤ Yf k₁ k₂ k₃ := by
  unfold Yf; linarith [fcap_nonneg h₁, fcap_nonneg h₂, fcap_nonneg h₃]

omit h₁ h₂ h₃ in
theorem Yf_le_sig : Yf k₁ k₂ k₃ ≤ sig3 k₁ k₂ k₃ := by
  unfold Yf sig3; linarith [fcap_le k₁, fcap_le k₂, fcap_le k₃]

omit h₁ h₂ h₃ in
theorem Yf_le_three_tau : Yf k₁ k₂ k₃ ≤ 3 * (tauQ : ℝ) := by
  unfold Yf; linarith [fcap_le_tau k₁, fcap_le_tau k₂, fcap_le_tau k₃]

theorem sig_nonneg : 0 ≤ sig3 k₁ k₂ k₃ := by unfold sig3; linarith

theorem Hf_nonneg : 0 ≤ Hf k₁ k₂ k₃ := by
  unfold Hf sig3
  have := fcap_nonneg h₁; have := fcap_nonneg h₂; have := fcap_nonneg h₃
  have a1 : 0 ≤ fcap k₁ * (k₂ + k₃) := by positivity
  have a2 : 0 ≤ fcap k₂ * (k₁ + k₃) := by positivity
  have a3 : 0 ≤ fcap k₃ * (k₁ + k₂) := by positivity
  nlinarith

omit h₁ h₂ h₃ in
theorem Vf_nonneg : 0 ≤ Vf k₁ k₂ k₃ := by
  unfold Vf Sf2 Yf
  nlinarith [sq_nonneg (fcap k₁ - fcap k₂), sq_nonneg (fcap k₁ - fcap k₃),
    sq_nonneg (fcap k₂ - fcap k₃)]

theorem delf_eq : delf k₁ k₂ k₃
    = (tauQ : ℝ) * (k₁ - fcap k₁) / ((tauQ : ℝ) + (k₁ - fcap k₁))
      + (tauQ : ℝ) * (k₂ - fcap k₂) / ((tauQ : ℝ) + (k₂ - fcap k₂))
      + (tauQ : ℝ) * (k₃ - fcap k₃) / ((tauQ : ℝ) + (k₃ - fcap k₃)) := by
  unfold delf; rw [del_term h₁, del_term h₂, del_term h₃]

theorem delf_nonneg : 0 ≤ delf k₁ k₂ k₃ := by
  rw [delf_eq h₁ h₂ h₃]
  have := phi_nonneg (sub_nonneg.2 (fcap_le k₁))
  have := phi_nonneg (sub_nonneg.2 (fcap_le k₂))
  have := phi_nonneg (sub_nonneg.2 (fcap_le k₃))
  linarith

/-- `δ ≥ τ x/(τ + x)` with `x = σ - Y`. -/
theorem delf_ge : (tauQ : ℝ) * (sig3 k₁ k₂ k₃ - Yf k₁ k₂ k₃)
    / ((tauQ : ℝ) + (sig3 k₁ k₂ k₃ - Yf k₁ k₂ k₃)) ≤ delf k₁ k₂ k₃ := by
  rw [delf_eq h₁ h₂ h₃]
  have e : sig3 k₁ k₂ k₃ - Yf k₁ k₂ k₃ = (k₁ - fcap k₁) + (k₂ - fcap k₂) + (k₃ - fcap k₃) := by
    unfold sig3 Yf; ring
  rw [e]
  have a1 := sub_nonneg.2 (fcap_le k₁)
  have a2 := sub_nonneg.2 (fcap_le k₂)
  have a3 := sub_nonneg.2 (fcap_le k₃)
  have s1 := phi_subadd (add_nonneg a1 a2) a3
  have s2 := phi_subadd a1 a2
  linarith

omit h₁ h₂ h₃ in
/-- `∑ k_i² ≥ σ²/3`. -/
theorem sumsq_ge : sig3 k₁ k₂ k₃ ^ 2 / 3 ≤ k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 := by
  unfold sig3
  nlinarith [sq_nonneg (k₁ - k₂), sq_nonneg (k₁ - k₃), sq_nonneg (k₂ - k₃)]

theorem sumsq_le_sq : k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 ≤ sig3 k₁ k₂ k₃ ^ 2 := by
  unfold sig3
  nlinarith [mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃]

/-- `∑ k_i² ≤ n d² + (σ - n d)²` for `k_i ∈ [0, d]`, `σ ∈ [n d, (n+1) d]`, `n ≤ 2`. -/
theorem sumsq_le_cell {d : ℝ} {n : ℕ} (hn : n ≤ 2) (hd₁ : k₁ ≤ d) (hd₂ : k₂ ≤ d)
    (hd₃ : k₃ ≤ d) (hl : (n : ℝ) * d ≤ sig3 k₁ k₂ k₃)
    (hh : sig3 k₁ k₂ k₃ ≤ ((n : ℝ) + 1) * d) :
    k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 ≤ (n : ℝ) * d ^ 2 + (sig3 k₁ k₂ k₃ - (n : ℝ) * d) ^ 2 := by
  interval_cases n
  · simpa using sumsq_le_sq h₁ h₂ h₃
  · -- d ≤ σ ≤ 2d: need k₁k₂ + k₁k₃ + k₂k₃ ≥ d (σ - d)
    simp only [Nat.cast_one, one_mul] at hl hh ⊢
    unfold sig3 at hl hh ⊢
    have key : d * (k₁ + k₂ + k₃ - d) ≤ k₁ * k₂ + k₁ * k₃ + k₂ * k₃ := by
      by_cases c12 : d ≤ k₁ + k₂
      · nlinarith [mul_nonneg (sub_nonneg.2 hd₁) (sub_nonneg.2 hd₂),
          mul_nonneg h₃ (sub_nonneg.2 c12)]
      by_cases c13 : d ≤ k₁ + k₃
      · nlinarith [mul_nonneg (sub_nonneg.2 hd₁) (sub_nonneg.2 hd₃),
          mul_nonneg h₂ (sub_nonneg.2 c13)]
      by_cases c23 : d ≤ k₂ + k₃
      · nlinarith [mul_nonneg (sub_nonneg.2 hd₂) (sub_nonneg.2 hd₃),
          mul_nonneg h₁ (sub_nonneg.2 c23)]
      push Not at c12 c13 c23
      -- every `k_i ≥ σ - d =: r ≥ 0`
      have r0 : 0 ≤ k₁ + k₂ + k₃ - d := by linarith
      have e1 : k₁ + k₂ + k₃ - d ≤ k₁ := by linarith
      have e2 : k₁ + k₂ + k₃ - d ≤ k₂ := by linarith
      have e3 : k₁ + k₂ + k₃ - d ≤ k₃ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left e2 h₁, mul_le_mul_of_nonneg_left e3 h₁,
        mul_le_mul_of_nonneg_left e3 h₂, mul_nonneg r0 h₁, mul_nonneg r0 h₂, mul_nonneg r0 h₃]
    nlinarith
  · simp only [Nat.cast_ofNat] at hl hh ⊢
    unfold sig3 at hl hh ⊢
    have a1 : 0 ≤ d - k₁ := by linarith
    have a2 : 0 ≤ d - k₂ := by linarith
    have a3 : 0 ≤ d - k₃ := by linarith
    nlinarith [mul_nonneg a1 a2, mul_nonneg a1 a3, mul_nonneg a2 a3]

end general

/-! ### The region `m ≤ τ` -/

section low

variable (hm : mx3 k₁ k₂ k₃ ≤ (tauQ : ℝ))
include hm

theorem fcaps_low : fcap k₁ = k₁ ∧ fcap k₂ = k₂ ∧ fcap k₃ = k₃ := by
  obtain ⟨a, b, c⟩ := mx3_le_iff.1 hm
  exact ⟨fcap_of_le a, fcap_of_le b, fcap_of_le c⟩

theorem Yf_low : Yf k₁ k₂ k₃ = sig3 k₁ k₂ k₃ := by
  obtain ⟨a, b, c⟩ := fcaps_low hm; unfold Yf sig3; rw [a, b, c]

theorem Hf_low : Hf k₁ k₂ k₃ = sig3 k₁ k₂ k₃ ^ 2 - (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) := by
  obtain ⟨a, b, c⟩ := fcaps_low hm; unfold Hf; rw [a, b, c]; unfold sig3; ring

theorem Vf_low : Vf k₁ k₂ k₃ = (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) - sig3 k₁ k₂ k₃ ^ 2 / 3 := by
  obtain ⟨a, b, c⟩ := fcaps_low hm; unfold Vf Sf2; rw [Yf_low hm, a, b, c]

theorem delf_low (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃) : delf k₁ k₂ k₃ = 0 := by
  rw [delf_eq h₁ h₂ h₃]
  obtain ⟨a, b, c⟩ := fcaps_low hm
  rw [a, b, c]; simp

end low

/-! ### The region `m > τ` -/

section high

variable (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (h₃ : 0 ≤ k₃) (hm : (tauQ : ℝ) < mx3 k₁ k₂ k₃)
include h₁ h₂ h₃ hm

theorem Yf_high : (tauQ : ℝ) ≤ Yf k₁ k₂ k₃ := by
  have f1 := fcap_nonneg h₁; have f2 := fcap_nonneg h₂; have f3 := fcap_nonneg h₃
  unfold Yf
  rcases lt_mx3_iff.1 hm with h | h | h
  · rw [fcap_of_ge h.le]; linarith
  · rw [fcap_of_ge h.le] at *; linarith
  · rw [fcap_of_ge h.le] at *; linarith

omit hm in
theorem Hf_ge : sig3 k₁ k₂ k₃ * (Yf k₁ k₂ k₃ - (tauQ : ℝ)) ≤ Hf k₁ k₂ k₃ := by
  have e : Hf k₁ k₂ k₃ = Yf k₁ k₂ k₃ * sig3 k₁ k₂ k₃
      - (fcap k₁ * k₁ + fcap k₂ * k₂ + fcap k₃ * k₃) := by
    unfold Hf Yf; ring
  rw [e]
  have a1 : fcap k₁ * k₁ ≤ (tauQ : ℝ) * k₁ := mul_le_mul_of_nonneg_right (fcap_le_tau _) h₁
  have a2 : fcap k₂ * k₂ ≤ (tauQ : ℝ) * k₂ := mul_le_mul_of_nonneg_right (fcap_le_tau _) h₂
  have a3 : fcap k₃ * k₃ ≤ (tauQ : ℝ) * k₃ := mul_le_mul_of_nonneg_right (fcap_le_tau _) h₃
  unfold sig3
  nlinarith

omit h₁ h₂ h₃ in
theorem Vf_high : (3 * (tauQ : ℝ) - Yf k₁ k₂ k₃) ^ 2 / 6 ≤ Vf k₁ k₂ k₃ := by
  unfold Vf Sf2 Yf
  rcases lt_mx3_iff.1 hm with h | h | h
  · rw [fcap_of_ge h.le]; nlinarith [sq_nonneg (fcap k₂ - fcap k₃)]
  · rw [fcap_of_ge h.le]; nlinarith [sq_nonneg (fcap k₁ - fcap k₃)]
  · rw [fcap_of_ge h.le]; nlinarith [sq_nonneg (fcap k₁ - fcap k₂)]

end high

end

end Papers.turan_poisson_insertion.S7
