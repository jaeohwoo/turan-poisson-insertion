/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Heavy

/-!
# The quantitative gap for every fixed uniformity (§4)

Combining the assembly of §4.3 with Lemma 4.1 (`lemma_4_1`) and Lemma 4.2 (`lemma_4_2`):
for every regular pattern with `ℓ ≥ 2` (that is, `r = ℓ + 1 ≥ 3`) and every positive label law,
`A^ℓ p ≥ ℓ! / (1 - ε_r)` with `ε_r = s_r^ℓ / (8 ℓ!)` and `s_r = (4r)^{-6}`.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {ℓ : ℕ} {W : (X → ℕ) → Prop} {x : X → ℝ}

/-- The diagonal edges give `p > 0`. -/
theorem pmass_pos (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) : 0 < pmass ℓ W x := by
  classical
  obtain ⟨i⟩ : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hsum
  have hcnt : cnt (fun _ : Fin (ℓ + 1) => i) = Pi.single i (ℓ + 1) := by
    funext k
    simp only [cnt, Pi.single_apply]
    by_cases hk : k = i
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  unfold pmass
  have hterm : ∀ y : Fin (ℓ + 1) → X, 0 ≤ (∏ j, x (y j)) * if W (cnt y) then (1 : ℝ) else 0 :=
    fun y => mul_nonneg (Finset.prod_nonneg fun j _ => (hx _).le) (by split_ifs <;> norm_num)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y _ => hterm y)
    (Finset.mem_univ (fun _ : Fin (ℓ + 1) => i)))
  simp only [hcnt, hdiag i, ↓reduceIte, mul_one]
  exact Finset.prod_pos fun j _ => hx i

/-- **The quantitative gap (§4).** For every pattern `W` that is regular for the positive label
law `x`, with `ℓ ≥ 2`,
`A^ℓ p ≥ ℓ! / (1 - ε_r)`, `ε_r = ((4r)^{-6})^ℓ / (8 ℓ!)`, `r = ℓ + 1`. -/
theorem main_theorem (hℓ : 2 ≤ ℓ) (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular ℓ W x) :
    (ℓ.factorial : ℝ) / (1 - ((1 / (4 * ((ℓ : ℝ) + 1))) ^ 6) ^ ℓ / (8 * ℓ.factorial))
      ≤ (Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x := by
  have hp := pmass_pos hdiag hx hsum
  set h : ℝ := pmass ℓ W x ^ (1 / (ℓ : ℝ)) with hdef
  have hh : 0 < h := Real.rpow_pos_of_pos hp _
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    positivity
  have hhp : h ^ ℓ = pmass ℓ W x := by
    rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, one_div_mul_cancel hℓ0,
      Real.rpow_one]
  exact assembly hdiag (by omega) hx hsum hh hreg hhp (lemma_4_1 hdiag hx hh hhp)
    (lemma_4_2 hℓ hdiag hx hsum hh hreg hhp)

end

end Papers.turan_poisson_insertion
