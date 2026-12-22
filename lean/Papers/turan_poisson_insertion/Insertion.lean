/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The insertion identity (Lemma 3.1)

Labels form a finite type `X`. A list is a count vector `n : X → ℕ`, and the feasible lists
form a finset `S` that is closed under deleting a position: if `n + e_i ∈ S` then `n ∈ S`.
The unnormalized Poisson weight is `∏ᵢ (z xᵢ)^{nᵢ} / nᵢ!`. Lemma 3.1 of the manuscript,
summed against the weight (so before dividing by the partition function), reads

`∑_{n ∈ S} wt n · ∑ᵢ nᵢ F(n - eᵢ, i) = z ∑_{n ∈ S} wt n · ∑ᵢ xᵢ 1[n + eᵢ ∈ S] F(n, i)`.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The unit count vector at label `i`. -/
@[expose] def unit (i : X) : X → ℕ := Pi.single i 1

/-- Unnormalized Poisson weight of a count vector. -/
@[expose] noncomputable def wt (z : ℝ) (x : X → ℝ) (n : X → ℕ) : ℝ :=
  ∏ j, (z * x j) ^ n j / ((n j).factorial : ℝ)

omit [Fintype X] in
theorem add_unit_apply (n : X → ℕ) (i j : X) :
    (n + unit i) j = if j = i then n j + 1 else n j := by
  by_cases h : j = i
  · subst h; simp [unit]
  · simp [unit, h]

omit [Fintype X] in
theorem add_unit_sub_unit (n : X → ℕ) (i : X) : n + unit i - unit i = n := by
  funext j; simp [unit]

omit [Fintype X] in
theorem sub_unit_add_unit (n : X → ℕ) (i : X) (h : 0 < n i) : n - unit i + unit i = n := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [unit]; omega
  · simp [unit, hj]

/-- Shifting one count: `wt (m + eᵢ) · (mᵢ + 1) = z xᵢ · wt m`. -/
theorem wt_add_unit (z : ℝ) (x : X → ℝ) (m : X → ℕ) (i : X) :
    wt z x (m + unit i) * ((m i : ℝ) + 1) = z * x i * wt z x m := by
  unfold wt
  have split : ∀ f : X → ℝ, ∏ j, f j = f i * ∏ j ∈ univ.erase i, f j :=
    fun f => (Finset.mul_prod_erase univ f (Finset.mem_univ i)).symm
  rw [split, split]
  have hrest : ∏ j ∈ univ.erase i, (z * x j) ^ (m + unit i) j / (((m + unit i) j).factorial : ℝ)
      = ∏ j ∈ univ.erase i, (z * x j) ^ m j / ((m j).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h0 : unit i j = 0 := by simp [unit, hji]
    simp [h0]
  have hi : (m + unit i) i = m i + 1 := by simp [unit]
  rw [hrest, hi, Nat.factorial_succ]
  have hf : ((m i).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hm : ((m i : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Lemma 3.1 at a fixed label `i`, against the unnormalized weight. -/
theorem insertion_single (S : Finset (X → ℕ))
    (hS : ∀ n i, n + unit i ∈ S → n ∈ S) (z : ℝ) (x : X → ℝ) (F : (X → ℕ) → X → ℝ) (i : X) :
    ∑ n ∈ S, wt z x n * ((n i : ℝ) * F (n - unit i) i)
      = z * x i * ∑ m ∈ S, wt z x m * (if m + unit i ∈ S then F m i else 0) := by
  classical
  -- restrict both sides to the terms that can be nonzero
  have hL : ∑ n ∈ S, wt z x n * ((n i : ℝ) * F (n - unit i) i)
      = ∑ n ∈ S.filter (fun n => 0 < n i), wt z x n * ((n i : ℝ) * F (n - unit i) i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · have : n i = 0 := by omega
      simp [this]
  have hR : ∑ m ∈ S, wt z x m * (if m + unit i ∈ S then F m i else 0)
      = ∑ m ∈ S.filter (fun m => m + unit i ∈ S), wt z x m * F m i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [hL, hR, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun m => m + unit i) (fun n => n - unit i) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    refine ⟨hm.2, ?_⟩
    simp [unit]
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    have h := sub_unit_add_unit n i hn.2
    refine ⟨hS _ _ (h ▸ hn.1), ?_⟩
    rw [h]; exact hn.1
  · intro m _; exact add_unit_sub_unit m i
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact sub_unit_add_unit n i hn.2
  · intro m _
    rw [add_unit_sub_unit]
    have h := wt_add_unit z x m i
    have hc : ((m + unit i) i : ℝ) = (m i : ℝ) + 1 := by simp [unit]
    rw [hc]
    linear_combination (-(F m i)) * h

/-- **Lemma 3.1** (insertion identity), against the unnormalized weight:
`∑ₙ wt n ∑ᵢ nᵢ F(n - eᵢ, i) = z ∑ₙ wt n ∑ᵢ xᵢ 1[n + eᵢ ∈ S] F(n, i)`. -/
theorem insertion_identity (S : Finset (X → ℕ))
    (hS : ∀ n i, n + unit i ∈ S → n ∈ S) (z : ℝ) (x : X → ℝ) (F : (X → ℕ) → X → ℝ) :
    ∑ n ∈ S, wt z x n * ∑ i, (n i : ℝ) * F (n - unit i) i
      = z * ∑ n ∈ S, wt z x n * ∑ i, x i * (if n + unit i ∈ S then F n i else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [insertion_single S hS z x F i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end

end Papers.turan_poisson_insertion
