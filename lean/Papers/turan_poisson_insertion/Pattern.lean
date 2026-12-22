/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Gibbs

/-!
# Patterns, feasible lists and the repair deficit

A list is a count vector `n : X → ℕ`; its sub-lists of `r = ℓ + 1` positions are the count
vectors `m ≤ n` with `len m = ℓ + 1`. Since a pattern `W` is symmetric, it is a predicate on
such count vectors. A list is feasible if `W` vanishes on all its sub-lists of size `r`. The
diagonal condition `W(i, …, i) = 1` reads `W (Pi.single i (ℓ + 1))`.

Main results:
* `lists`: the finite set of feasible lists, closed under deletion;
* `fail_has_edge`: a feasible list into which `a` cannot be inserted has a link edge;
* `repair_deficit_pointwise`: `#repairs + ℓ 1_{two disjoint link edges} ≤ ℓ 1_{fail}`;
* `delta_ge`: `ℓ q - E P_del ≥ ℓ D`, i.e. `Δ ≥ ℓ D`.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (ℓ : ℕ) (W : (X → ℕ) → Prop)

/-- A list is feasible if `W` vanishes on each of its sub-lists of `ℓ + 1` positions. -/
@[expose] def Feasible (n : X → ℕ) : Prop := ∀ m, m ≤ n → len m = ℓ + 1 → ¬ W m

open Classical in
/-- The finite set of feasible lists. -/
@[expose] noncomputable def lists : Finset (X → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (ℓ + 1)).filter (Feasible ℓ W)

/-- A link edge of the root `a` in the list `n`: `ℓ` positions completing a forbidden edge. -/
@[expose] def LinkEdge (n : X → ℕ) (a : X) (b : X → ℕ) : Prop :=
  b ≤ n ∧ len b = ℓ ∧ W (b + unit a)

/-- The link of `a` in `n` contains two disjoint edges. -/
@[expose] def TwoDisjoint (n : X → ℕ) (a : X) : Prop :=
  ∃ b₁ b₂ : X → ℕ, b₁ + b₂ ≤ n ∧ LinkEdge ℓ W n a b₁ ∧ LinkEdge ℓ W n a b₂

variable {ℓ W}

omit [DecidableEq X] in
theorem len_mono {a b : X → ℕ} (h : a ≤ b) : len a ≤ len b :=
  Finset.sum_le_sum fun i _ => h i

theorem mem_lists (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (n : X → ℕ) :
    n ∈ lists ℓ W ↔ Feasible ℓ W n := by
  classical
  unfold lists
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  by_contra hi
  push Not at hi
  refine h (Pi.single i (ℓ + 1)) (fun j => ?_) ?_ (hdiag i)
  · by_cases hj : j = i
    · subst hj; simpa using hi
    · simp [hj]
  · simp [len]

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1)))
include hdiag

theorem lists_down (n : X → ℕ) (i : X) (h : n + unit i ∈ lists ℓ W) : n ∈ lists ℓ W := by
  rw [mem_lists hdiag] at h ⊢
  intro m hm hlen
  exact h m (hm.trans fun j => Nat.le_add_right _ _) hlen

omit hdiag [DecidableEq X] in
theorem feasible_zero : Feasible ℓ W (0 : X → ℕ) := by
  intro m hm hlen
  have : m = 0 := le_antisymm hm fun j => Nat.zero_le _
  subst this
  simp [len] at hlen

theorem zero_mem_lists : (0 : X → ℕ) ∈ lists ℓ W := (mem_lists hdiag 0).2 feasible_zero

theorem unit_mem_lists (hℓ : 1 ≤ ℓ) (i : X) : unit i ∈ lists ℓ W := by
  rw [mem_lists hdiag]
  intro m hm hlen
  have := len_mono hm
  rw [len_unit] at this
  omega

/-- A feasible list into which `a` cannot be inserted has a link edge for `a`. -/
theorem fail_has_edge {n : X → ℕ} {a : X} (hn : n ∈ lists ℓ W) (ha : n + unit a ∉ lists ℓ W) :
    ∃ b, LinkEdge ℓ W n a b := by
  rw [mem_lists hdiag] at hn ha
  unfold Feasible at ha
  push Not at ha
  obtain ⟨m, hm, hlen, hW⟩ := ha
  have hnot : ¬ m ≤ n := fun h => hn m h hlen hW
  have hma : 0 < m a := by
    by_contra h0
    push Not at h0
    apply hnot
    intro j
    have hj := hm j
    by_cases hja : j = a
    · subst hja
      have : m j = 0 := Nat.eq_zero_of_le_zero h0
      rw [this]
      exact Nat.zero_le _
    · simpa [unit, Pi.single_apply, hja] using hj
  refine ⟨m - unit a, fun j => ?_, ?_, ?_⟩
  · have hj := hm j
    by_cases hja : j = a
    · subst hja; simp [unit] at hj ⊢; omega
    · simpa [unit, Pi.single_apply, hja] using hj
  · have := len_sub_unit m a hma
    rw [hlen] at this
    omega
  · rwa [sub_unit_add_unit m a hma]

/-- A position whose deletion repairs `a` lies in every link edge, with full multiplicity. -/
theorem repair_full {n b : X → ℕ} {a i : X} (hb : LinkEdge ℓ W n a b)
    (hrep : n - unit i + unit a ∈ lists ℓ W) (hi : 0 < n i) : b i = n i := by
  obtain ⟨hbn, hlen, hW⟩ := hb
  by_contra hne
  have hlt : b i < n i := lt_of_le_of_ne (hbn i) hne
  have hle : b ≤ n - unit i := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [unit]; omega
    · simpa [unit, Pi.single_apply, hj] using hbn j
  rw [mem_lists hdiag] at hrep
  refine hrep (b + unit a) (fun j => Nat.add_le_add_right (hle j) _) ?_ hW
  rw [len_add, len_unit, hlen]

open Classical in
/-- **The repair deficit**, pointwise: for a feasible list `n` and a root `a`,
`#repairs + ℓ 1_{two disjoint edges} ≤ ℓ 1_{fail}`. -/
theorem repair_deficit_pointwise {n : X → ℕ} (hn : n ∈ lists ℓ W) (a : X) :
    (∑ i, (n i : ℝ) * (if n + unit a ∉ lists ℓ W ∧ n - unit i + unit a ∈ lists ℓ W then 1 else 0))
      + ℓ * (if TwoDisjoint ℓ W n a then 1 else 0)
      ≤ ℓ * (if n + unit a ∉ lists ℓ W then 1 else 0) := by
  by_cases hf : n + unit a ∈ lists ℓ W
  · have hno : ¬ TwoDisjoint ℓ W n a := by
      rintro ⟨b₁, b₂, -, ⟨hb₁, hl₁, hW₁⟩, -⟩
      rw [mem_lists hdiag] at hf
      refine hf (b₁ + unit a) (fun j => Nat.add_le_add_right (hb₁ j) _) ?_ hW₁
      rw [len_add, len_unit, hl₁]
    simp [hf, hno]
  · obtain ⟨b, hb⟩ := fail_has_edge hdiag hn hf
    have hterm : ∀ i, (n i : ℝ) *
        (if n + unit a ∉ lists ℓ W ∧ n - unit i + unit a ∈ lists ℓ W then 1 else 0) ≤ b i := by
      intro i
      split_ifs with h
      · rcases Nat.eq_zero_or_pos (n i) with h0 | hp
        · simp [h0]
        · rw [repair_full hdiag hb h.2 hp]; simp
      · simp
    have hsum : (∑ i, (n i : ℝ) *
        (if n + unit a ∉ lists ℓ W ∧ n - unit i + unit a ∈ lists ℓ W then 1 else 0)) ≤ ℓ := by
      calc _ ≤ ∑ i, (b i : ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = ℓ := by
          have := hb.2.1
          unfold len at this
          exact_mod_cast this
    by_cases hd : TwoDisjoint ℓ W n a
    · obtain ⟨b₁, b₂, hsub, hb₁, hb₂⟩ := hd
      have hzero : ∀ i, (n i : ℝ) *
          (if n + unit a ∉ lists ℓ W ∧ n - unit i + unit a ∈ lists ℓ W then 1 else 0) = 0 := by
        intro i
        split_ifs with h
        · rcases Nat.eq_zero_or_pos (n i) with h0 | hp
          · simp [h0]
          · have e₁ := repair_full hdiag hb₁ h.2 hp
            have e₂ := repair_full hdiag hb₂ h.2 hp
            have := hsub i
            simp only [Pi.add_apply] at this
            omega
        · simp
      have hd' : TwoDisjoint ℓ W n a := ⟨b₁, b₂, hsub, hb₁, hb₂⟩
      simp only [Finset.sum_congr rfl fun i _ => hzero i, Finset.sum_const_zero]
      simp [hf, hd']
    · have e1 : (if TwoDisjoint ℓ W n a then (1 : ℝ) else 0) = 0 := by simp [hd]
      have e2 : (if n + unit a ∉ lists ℓ W then (1 : ℝ) else 0) = 1 := by simp [hf]
      rw [e1, e2]
      linarith

/-! ### Expectations -/

open Classical in
/-- The probability, for a fresh root of law `x`, that the link has two disjoint edges. -/
@[expose] noncomputable def disj (x : X → ℝ) (n : X → ℕ) : ℝ :=
  ∑ a, x a * if TwoDisjoint ℓ W n a then 1 else 0

omit hdiag in
open Classical in
theorem one_sub_ins (x : X → ℝ) (hsum : ∑ i, x i = 1) (S : Finset (X → ℕ)) (n : X → ℕ) :
    1 - ins S x n = ∑ a, x a * if n + unit a ∉ S then 1 else 0 := by
  conv_lhs => rw [← hsum]
  unfold ins
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : n + unit a ∈ S <;> simp [h]

/-- Pointwise: `P_del(n) + ℓ D(n) ≤ ℓ (1 - U(n))` on feasible lists. -/
theorem pdel_add_disj_le (x : X → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    {n : X → ℕ} (hn : n ∈ lists ℓ W) :
    pdel (lists ℓ W) x n + ℓ * disj (ℓ := ℓ) (W := W) x n
      ≤ ℓ * (1 - ins (lists ℓ W) x n) := by
  classical
  rw [one_sub_ins x hsum]
  unfold pdel disj
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := repair_deficit_pointwise hdiag hn a
  have hxa := hx a
  have e1 : (ℓ : ℝ) * (x a * if TwoDisjoint ℓ W n a then 1 else 0)
      = x a * (ℓ * if TwoDisjoint ℓ W n a then 1 else 0) := by ring
  have e2 : (ℓ : ℝ) * (x a * if n + unit a ∉ lists ℓ W then 1 else 0)
      = x a * (ℓ * if n + unit a ∉ lists ℓ W then 1 else 0) := by ring
  rw [e1, e2, ← mul_add]
  exact mul_le_mul_of_nonneg_left h hxa

/-- **`Δ ≥ ℓ D`**: `ℓ q - E P_del ≥ ℓ E D` with `q = 1 - w`. -/
theorem delta_ge (x : X → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) {z : ℝ} (hz : 0 ≤ z) :
    ℓ * expect (lists ℓ W) x z (disj (ℓ := ℓ) (W := W) x)
      ≤ ℓ * (1 - expect (lists ℓ W) x z (ins (lists ℓ W) x))
        - expect (lists ℓ W) x z (pdel (lists ℓ W) x) := by
  have hZ := partition_pos (lists ℓ W) x hz hx (zero_mem_lists hdiag)
  have h := expect_mono hz hx hZ fun n hn => pdel_add_disj_le hdiag x hx hsum hn
  have e1 : expect (lists ℓ W) x z
      (fun n => pdel (lists ℓ W) x n + ℓ * disj (ℓ := ℓ) (W := W) x n)
      = expect (lists ℓ W) x z (pdel (lists ℓ W) x)
        + ℓ * expect (lists ℓ W) x z (disj (ℓ := ℓ) (W := W) x) := by
    rw [expect_add, expect_mul_left]
  have e2 : expect (lists ℓ W) x z (fun n => (ℓ : ℝ) * (1 - ins (lists ℓ W) x n))
      = ℓ * (1 - expect (lists ℓ W) x z (ins (lists ℓ W) x)) := by
    have : expect (lists ℓ W) x z (fun n => (ℓ : ℝ) * (1 - ins (lists ℓ W) x n))
        = expect (lists ℓ W) x z (fun n => (ℓ : ℝ) * (fun _ => (1 : ℝ)) n
            + (-(ℓ : ℝ)) * ins (lists ℓ W) x n + 0 * ins (lists ℓ W) x n) :=
      expect_congr fun n _ => by ring
    rw [this, expect_comb, expect_const 1 hZ.ne']
    ring
  rw [e1, e2] at h
  linarith

omit hdiag in
theorem disj_nonneg (x : X → ℝ) (hx : ∀ i, 0 ≤ x i) (n : X → ℕ) :
    0 ≤ disj (ℓ := ℓ) (W := W) x n := by
  classical
  unfold disj
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hx a) (by split_ifs <;> norm_num)

end

end Papers.turan_poisson_insertion
