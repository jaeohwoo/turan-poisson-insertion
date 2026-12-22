/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The differential identity (Lemma 3.2)

This file checks the deterministic steps of Lemma 3.2 of the manuscript.

* `regression_min`: `Var(U - ξ N) ≥ Var U - Cov(N,U)² / Var N`, with equality at the
  regression coefficient, so `V_res = Var U - Cov² / Var N`.
* `pdel_formula`: from `P_del = u + z Var U`, `Var N = z (w - u)` and `Cov(N,U) = -u`,
  one gets `P_del = u w / (w - u) + z V_res`  (equation (3.4)).
* `repair_deficit`: the pointwise bound `ℓ 1_fail - #repairs ≥ ℓ 1_{two disjoint edges}`,
  which gives `Δ ≥ ℓ D`.
* `w_sub_u_ge`: `Δ ≥ 0` implies `w - u ≥ w^{ℓ+1}`.
* `bracket_identity` and `flow_derivative`: `-t R'(t)` equals
  `ℓ! (w - u) / (t^ℓ w^{ℓ+1}) · (Δ + z V_res)`  (equation (3.3)).
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

/-! ### Regression of `U` on `N` -/

/-- The variance of `U - ξ N`, written through `Var U = c`, `Cov(N,U) = b`, `Var N = a`,
is minimized at `ξ = b / a`, with minimum `c - b² / a`. -/
theorem regression_min (a b c : ℝ) (ha : 0 < a) :
    (∀ ξ : ℝ, c - b ^ 2 / a ≤ c - 2 * ξ * b + ξ ^ 2 * a) ∧
      c - 2 * (b / a) * b + (b / a) ^ 2 * a = c - b ^ 2 / a := by
  refine ⟨fun ξ => ?_, ?_⟩
  · have key : c - 2 * ξ * b + ξ ^ 2 * a - (c - b ^ 2 / a) = (ξ * a - b) ^ 2 / a := by
      field_simp; ring
    have : 0 ≤ (ξ * a - b) ^ 2 / a := by positivity
    linarith
  · field_simp; ring

/-- Equation (3.4): with `Var N = z (w - u)`, `Cov(N,U) = -u` and
`V_res = Var U - Cov² / Var N`, the identity `P_del = u + z Var U` becomes
`P_del = u w / (w - u) + z V_res`. -/
theorem pdel_formula (z w u varU : ℝ) (hz : 0 < z) (hwu : 0 < w - u) :
    u + z * varU = u * w / (w - u) + z * (varU - (-u) ^ 2 / (z * (w - u))) := by
  field_simp
  ring

/-! ### The repair deficit -/

/-- For a link `E` of `ℓ`-sets of positions, a repair is a position lying in every edge
(counted only when the root fails, that is, when `E` is nonempty). -/
@[expose] def repairs {P : Type*} [DecidableEq P] (V : Finset P) (E : Finset (Finset P)) : ℕ :=
  if E.Nonempty then (V.filter fun p => ∀ e ∈ E, p ∈ e).card else 0

/-- The pointwise repair deficit: `#repairs + ℓ 1_{two disjoint edges} ≤ ℓ 1_{E ≠ ∅}`. -/
theorem repair_deficit {P : Type*} [DecidableEq P] (ℓ : ℕ) (V : Finset P)
    (E : Finset (Finset P)) (hcard : ∀ e ∈ E, e.card = ℓ) :
    repairs V E + (if ∃ e ∈ E, ∃ f ∈ E, Disjoint e f then ℓ else 0)
      ≤ if E.Nonempty then ℓ else 0 := by
  classical
  unfold repairs
  by_cases hne : E.Nonempty
  · simp only [hne, ite_true]
    split_ifs with hdis
    · obtain ⟨e, he, f, hf, hef⟩ := hdis
      have hempty : (V.filter fun p => ∀ g ∈ E, p ∈ g) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hp
        exact Finset.disjoint_left.mp hef (hp e he) (hp f hf)
      simp [hempty]
    · obtain ⟨e, he⟩ := hne
      have hsub : (V.filter fun p => ∀ g ∈ E, p ∈ g) ⊆ e := by
        intro p hp
        exact (Finset.mem_filter.mp hp).2 e he
      have := Finset.card_le_card hsub
      rw [hcard e he] at this
      omega
  · have hno : ¬ ∃ e ∈ E, ∃ f ∈ E, Disjoint e f := by
      rintro ⟨e, he, -⟩
      exact hne ⟨e, he⟩
    simp [hne, hno]

/-! ### The bound on `w - u` -/

/-- `w^k (1 + k (1 - w)) ≤ 1` on `[0, 1]`, i.e. `(1 - q)^{-k} ≥ 1 + k q`. -/
theorem pow_mul_bernoulli_le_one (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (k : ℕ) :
    w ^ k * (1 + k * (1 - w)) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : w ^ (k + 1) ≤ 1 := pow_le_one₀ h0 h1
    have hp0 : 0 ≤ w ^ k := pow_nonneg h0 k
    have expand : w ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - w))
        = w * (w ^ k * (1 + k * (1 - w))) + (1 - w) * w ^ (k + 1) := by
      push_cast; ring
    rw [expand]
    nlinarith [mul_le_mul_of_nonneg_left ih h0, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h1)]

/-- Lemma 3.2, the bound `w - u ≥ w^{ℓ+1}`: it follows from `Δ ≥ 0`, which by (3.4) and
`V_res ≥ 0` gives `u w / (w - u) ≤ ℓ q` with `q = 1 - w`. -/
theorem w_sub_u_ge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (w u : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hwu : 0 < w - u) (hΔ : u * w / (w - u) ≤ ℓ * (1 - w)) : w ^ (ℓ + 1) ≤ w - u := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  set q := 1 - w with hq
  have hq0 : 0 ≤ q := by linarith
  have h1 : u * w ≤ ((k + 1 : ℕ) : ℝ) * q * (w - u) := by
    rwa [div_le_iff₀ hwu] at hΔ
  push_cast at h1
  have hb := pow_mul_bernoulli_le_one w hw0.le hw1 k
  rw [← hq] at hb
  have hpos : 0 < 1 + (k : ℝ) * q := by positivity
  -- `(w - u)(1 + k q) ≥ w²`
  have h2 : w ^ 2 ≤ (w - u) * (1 + k * q) := by
    have : w = 1 - q := by linarith
    nlinarith
  -- `w^{k+2} (1 + k q) ≤ w²`
  have h3 : w ^ (k + 1 + 1) * (1 + k * q) ≤ w ^ 2 := by
    have : w ^ (k + 1 + 1) * (1 + k * q) = w ^ 2 * (w ^ k * (1 + k * q)) := by ring
    rw [this]
    nlinarith [sq_nonneg w]
  have h4 : w ^ (k + 1 + 1) * (1 + k * q) ≤ (w - u) * (1 + k * q) := h3.trans h2
  exact le_of_mul_le_mul_right h4 hpos

/-! ### The derivative of `R` -/

/-- The bracket of the logarithmic derivative, rewritten through (3.4):
`ℓ q - u - ℓ q u / w = (w - u)/w · (Δ + z V_res)` with `Δ = ℓ q - P_del`. -/
theorem bracket_identity (ℓ q u w z vres : ℝ) (hw : 0 < w) (hwu : 0 < w - u) :
    ℓ * q - u - ℓ * q * u / w
      = (w - u) / w * ((ℓ * q - (u * w / (w - u) + z * vres)) + z * vres) := by
  have hw' : w ≠ 0 := hw.ne'
  have hwu' : w - u ≠ 0 := hwu.ne'
  field_simp
  ring

/-- Logarithmic differentiation of `R(t) = ℓ! q / (t^ℓ w^ℓ)`, with `q = 1 - w` and
`u = t q'(t) = - t w'(t)`:
`R'(t) = -(1/t) · ℓ!/(t^ℓ w^ℓ) · (ℓ q - u - ℓ q u / w)`. -/
theorem flow_derivative {w : ℝ → ℝ} {w' t : ℝ} (ℓ : ℕ) (ht : 0 < t) (hw : 0 < w t)
    (hd : HasDerivAt w w' t) :
    HasDerivAt (fun s => (ℓ.factorial : ℝ) * (1 - w s) / (s ^ ℓ * w s ^ ℓ))
      (-(1 / t) * ((ℓ.factorial : ℝ) / (t ^ ℓ * w t ^ ℓ)) *
        (ℓ * (1 - w t) - (-t * w') - ℓ * (1 - w t) * (-t * w') / w t)) t := by
  have h1 : HasDerivAt (fun s => (ℓ.factorial : ℝ) * (1 - w s)) ((ℓ.factorial : ℝ) * (0 - w')) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hd).const_mul _
  have h2 : HasDerivAt (fun s => s ^ ℓ * w s ^ ℓ)
      ((ℓ : ℝ) * t ^ (ℓ - 1) * w t ^ ℓ + t ^ ℓ * ((ℓ : ℝ) * w t ^ (ℓ - 1) * w')) t :=
    (hasDerivAt_pow ℓ t).mul (hd.pow ℓ)
  have hne : t ^ ℓ * w t ^ ℓ ≠ 0 := by positivity
  convert h1.div h2 hne using 1
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · subst h0; field_simp [ht.ne']; ring
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have ht' : t ≠ 0 := ht.ne'
    have hw' : w t ≠ 0 := hw.ne'
    field_simp
    push_cast
    ring

/-- **Equation (3.3)** in closed form: at every `t > 0`,
`-t R'(t) = ℓ! (w - u) / (t^ℓ w^{ℓ+1}) · (Δ + z V_res)`, where `u = -t w'(t)`,
`Δ = ℓ (1 - w) - P_del` and `P_del = u w / (w - u) + z V_res` is (3.4). -/
theorem flow_identity {w : ℝ → ℝ} {w' t : ℝ} (ℓ : ℕ) (z vres : ℝ) (ht : 0 < t)
    (hw : 0 < w t) (hwu : 0 < w t - (-t * w')) (hd : HasDerivAt w w' t) :
    ∃ R' : ℝ, HasDerivAt (fun s => (ℓ.factorial : ℝ) * (1 - w s) / (s ^ ℓ * w s ^ ℓ)) R' t ∧
      -t * R' = (ℓ.factorial : ℝ) * (w t - (-t * w')) / (t ^ ℓ * w t ^ (ℓ + 1)) *
        ((ℓ * (1 - w t) - ((-t * w') * w t / (w t - (-t * w')) + z * vres)) + z * vres) := by
  refine ⟨_, flow_derivative ℓ ht hw hd, ?_⟩
  rw [bracket_identity (ℓ : ℝ) (1 - w t) (-t * w') (w t) z vres hw hwu]
  have ht' : t ≠ 0 := ht.ne'
  have hw' : w t ≠ 0 := hw.ne'
  have hwu' : w t - (-t * w') ≠ 0 := hwu.ne'
  field_simp
  ring

end

end Papers.turan_poisson_insertion
