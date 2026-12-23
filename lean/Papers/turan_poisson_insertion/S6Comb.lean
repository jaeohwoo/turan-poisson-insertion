/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S6Adjoint

/-!
# Section 6: second differences of the statistic `S` for triple patterns

For `S = lists 2 W` and a pair `(a, b)` with `G_{ab}(n) = 1` this file bounds the second
difference `∂_{ab} S` from above term by term, as in the proof of (6.2):

* (i) `d2_pairSum`: the second difference of the pair sum is `f(a,b) + f(b,a)`;
* (ii) `G1_sub_le` (new positions): `G_c(n+a) - G_c(n+a+b) ≤ W(a,b,c) + ∑_{i∈n} W(b,c,y_i)`;
* (iii) `G1_d2_le` (old positions): `G_c(n+a) + G_c(n+b) - G_c(n+a+b) - G_c(n) ≤ W(a,b,c)`;
* (iv) `G2_sub_le`: `G_{ce}(n) - G_{ce}(n+a) ≤ W(a,c,e) + ∑_{i∈n} [W(a,c,y_i) + W(a,e,y_i)]`
  on `G_a(n) = 1`;
* `d2_Sstat_le`: the resulting pointwise bound `∂_{ab} S ≤ Bd(a, b, n)`.
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Count vectors of length one and two -/

theorem eq_unit_of_len_one {c : X → ℕ} (hc : len c = 1) : ∃ e, c = unit e := by
  have hne : c ≠ 0 := by rintro rfl; simp [len] at hc
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  refine ⟨e, ?_⟩
  have hpos : 0 < c e := Nat.pos_of_ne_zero he
  have h1 := len_sub_unit c e hpos
  rw [hc] at h1
  have h0 : c - unit e = 0 := (len_eq_zero_iff _).1 (by omega)
  rw [← sub_unit_add_unit c e hpos, h0, zero_add]

theorem eq_unit2_of_len_two {c : X → ℕ} (hc : len c = 2) : ∃ e₁ e₂, c = unit e₁ + unit e₂ := by
  have hne : c ≠ 0 := by rintro rfl; simp [len] at hc
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hpos : 0 < c e := Nat.pos_of_ne_zero he
  have h1 := len_sub_unit c e hpos
  obtain ⟨e₂, h2⟩ := eq_unit_of_len_one (c := c - unit e) (by omega)
  refine ⟨e, e₂, ?_⟩
  rw [← sub_unit_add_unit c e hpos, h2, add_comm]

omit [Fintype X] in
/-- If `u ≤ m + e_b` but not `u ≤ m`, then `u` contains `b` and `u - e_b ≤ m`. -/
theorem peel {u m : X → ℕ} {b : X} (h : u ≤ m + unit b) (hn : ¬ u ≤ m) :
    0 < u b ∧ u - unit b ≤ m := by
  have hb : 0 < u b := by
    by_contra h0
    apply hn
    intro i
    have := h i
    by_cases hi : i = b
    · rw [hi, Nat.eq_zero_of_not_pos h0]; exact Nat.zero_le _
    · simpa [unit, Pi.single_apply, hi] using this
  refine ⟨hb, fun i => ?_⟩
  have := h i
  by_cases hi : i = b
  · subst hi; simp [unit] at this ⊢; omega
  · simpa [unit, Pi.single_apply, hi] using this

omit [Fintype X] in
theorem unit_le_add_unit {n : X → ℕ} {a e : X} (h : unit e ≤ n + unit a) : e = a ∨ 0 < n e := by
  by_cases hea : e = a
  · exact Or.inl hea
  · right
    have := h e
    simp [unit, hea] at this
    omega

omit [Fintype X] in
theorem unit_le_iff {n : X → ℕ} {e : X} : unit e ≤ n ↔ 0 < n e := by
  constructor
  · intro h; have := h e; simp [unit] at this; omega
  · intro h i
    by_cases hi : i = e
    · subst hi; simp [unit]; omega
    · simp [unit, hi]

variable {W : (X → ℕ) → Prop}

/-! ### Feasibility for triples -/

theorem not_mem_of_sub {A m : X → ℕ} (hm : m ≤ A) (hl : len m = 3) (hW : W m) :
    A ∉ lists 2 W := by
  classical
  intro hA
  unfold lists at hA
  exact (Finset.mem_filter.1 hA).2 m hm hl hW

theorem not_mem_of_edge {A u : X → ℕ} {c : X} (hu : u ≤ A) (hl : len u = 2)
    (hW : W (u + unit c)) : A + unit c ∉ lists 2 W :=
  not_mem_of_sub (m := u + unit c) (fun i => Nat.add_le_add_right (hu i) _)
    (by rw [len_add, len_unit, hl]) hW

omit [Fintype X] in
theorem Wt_eq_one {a b c : X} (hW : W (tri a b c)) : Wt W a b c = 1 := by
  classical
  unfold Wt Wi; simp [hW]

section comb

variable (hdiag : ∀ i, W (Pi.single i (2 + 1)))
include hdiag

/-- A feasible list into which `c` cannot be inserted contains a pair completing `c`. -/
theorem core {A : X → ℕ} {c : X} (hA : A ∈ lists 2 W) (hc : A + unit c ∉ lists 2 W) :
    ∃ e₁ e₂, unit e₁ + unit e₂ ≤ A ∧ W (tri e₁ e₂ c) := by
  obtain ⟨u, hu, hl, hW⟩ := fail_has_edge hdiag hA hc
  obtain ⟨e₁, e₂, rfl⟩ := eq_unit2_of_len_two hl
  exact ⟨e₁, e₂, hu, hW⟩

omit hdiag in
/-- A pair `u ≤ m + e_b` completing `c`, not inside `m`, is `{b, e}` with `e ∈ m`. -/
theorem peel_pair {u m : X → ℕ} {b : X} (h : u ≤ m + unit b) (hn : ¬ u ≤ m) (hl : len u = 2) :
    ∃ e, u = unit b + unit e ∧ unit e ≤ m := by
  obtain ⟨hb, hle⟩ := peel h hn
  have h1 := len_sub_unit u b hb
  obtain ⟨e, he⟩ := eq_unit_of_len_one (c := u - unit b) (by omega)
  refine ⟨e, ?_, he ▸ hle⟩
  rw [← sub_unit_add_unit u b hb, he, add_comm]

omit hdiag [DecidableEq X] in
theorem sum_ge_one {g : X → ℝ} (hg : ∀ e, 0 ≤ g e) {n : X → ℕ} {e : X} (hn : 0 < n e)
    (he : 1 ≤ g e) : 1 ≤ ∑ y, (n y : ℝ) * g y := by
  have h1 : (1 : ℝ) ≤ n e := by exact_mod_cast hn
  calc (1 : ℝ) ≤ (n e : ℝ) * g e := by nlinarith
    _ ≤ ∑ y, (n y : ℝ) * g y :=
      Finset.single_le_sum (f := fun y => (n y : ℝ) * g y)
        (fun y _ => mul_nonneg (Nat.cast_nonneg _) (hg y)) (Finset.mem_univ e)

/-- (ii) New positions: `G_c(n+a) - G_c(n+a+b) ≤ W(a,b,c) + ∑_{i ∈ n} W(b,c,y_i)`. -/
theorem G1_sub_le {n : X → ℕ} {a b : X} (hab : n + unit a + unit b ∈ lists 2 W) (c : X) :
    G1 (lists 2 W) c (n + unit a) - G1 (lists 2 W) c (n + unit a + unit b)
      ≤ Wt W a b c + ∑ e, (n e : ℝ) * Wt W b c e := by
  have hR : 0 ≤ Wt W a b c + ∑ e, (n e : ℝ) * Wt W b c e :=
    add_nonneg (Wt_nonneg _ _ _)
      (Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (Wt_nonneg _ _ _))
  unfold G1
  by_cases h1 : n + unit a + unit c ∈ lists 2 W
  · by_cases h2 : n + unit a + unit b + unit c ∈ lists 2 W
    · simp only [h1, h2, ↓reduceIte, sub_self]; exact hR
    · simp only [h1, h2, ↓reduceIte, sub_zero]
      obtain ⟨e₁, e₂, hu, hW⟩ := core hdiag hab h2
      have hnot : ¬ unit e₁ + unit e₂ ≤ n + unit a :=
        fun hle => not_mem_of_edge hle (len_unit2 _ _) hW h1
      obtain ⟨e, hue, hle⟩ := peel_pair hu hnot (len_unit2 _ _)
      have hW' : W (tri b e c) := by unfold tri; rw [← hue]; exact hW
      rcases unit_le_add_unit hle with rfl | hpos
      · rw [tri_swap12] at hW'
        rw [Wt_eq_one hW']
        have : 0 ≤ ∑ e, (n e : ℝ) * Wt W b c e :=
          Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg (n e)) (Wt_nonneg b c e)
        linarith
      · rw [tri_swap23] at hW'
        have := sum_ge_one (fun y => Wt_nonneg (W := W) b c y) hpos
          (le_of_eq (Wt_eq_one hW').symm)
        linarith [Wt_nonneg (W := W) a b c]
  · simp only [h1, ↓reduceIte, zero_sub]
    split_ifs <;> linarith

/-- (iii) Old positions: `G_c(n+a) + G_c(n+b) - G_c(n+a+b) - G_c(n) ≤ W(a,b,c)`. -/
theorem G1_d2_le {n : X → ℕ} {a b : X} (hab : n + unit a + unit b ∈ lists 2 W) (c : X) :
    G1 (lists 2 W) c (n + unit a) + G1 (lists 2 W) c (n + unit b)
      - G1 (lists 2 W) c (n + unit a + unit b) - G1 (lists 2 W) c n ≤ Wt W a b c := by
  have h0 := Wt_nonneg (W := W) a b c
  have h10 : n + unit a + unit c ∈ lists 2 W → n + unit c ∈ lists 2 W := fun h =>
    lists_down hdiag _ a (by rw [add_right_comm]; exact h)
  have h20 : n + unit b + unit c ∈ lists 2 W → n + unit c ∈ lists 2 W := fun h =>
    lists_down hdiag _ b (by rw [add_right_comm]; exact h)
  have hcomb : n + unit a + unit c ∈ lists 2 W → n + unit b + unit c ∈ lists 2 W →
      n + unit a + unit b + unit c ∉ lists 2 W → Wt W a b c = 1 := by
    intro g1 g2 g3
    obtain ⟨e₁, e₂, hu, hW⟩ := core hdiag hab g3
    have hnot : ¬ unit e₁ + unit e₂ ≤ n + unit a :=
      fun hle => not_mem_of_edge hle (len_unit2 _ _) hW g1
    obtain ⟨e, hue, hle⟩ := peel_pair hu hnot (len_unit2 _ _)
    have hW' : W (tri b e c) := by unfold tri; rw [← hue]; exact hW
    rcases unit_le_add_unit hle with rfl | hpos
    · rw [tri_swap12] at hW'; exact Wt_eq_one hW'
    · exfalso
      have hle' : unit b + unit e ≤ n + unit b := by
        rw [add_comm (unit b)]
        exact add_le_add_left (unit_le_iff.2 hpos) _
      exact not_mem_of_edge hle' (len_unit2 _ _) (by rw [← hue]; exact hW) g2
  unfold G1
  by_cases g1 : n + unit a + unit c ∈ lists 2 W <;>
  by_cases g2 : n + unit b + unit c ∈ lists 2 W <;>
  by_cases g3 : n + unit a + unit b + unit c ∈ lists 2 W <;>
  by_cases g0 : n + unit c ∈ lists 2 W <;>
  simp only [g1, g2, g3, g0, ↓reduceIte] <;>
  first
  | linarith
  | exact absurd (h10 g1) g0
  | exact absurd (h20 g2) g0
  | (rw [hcomb g1 g2 g3]; norm_num)

/-- (iv) `G_{ce}(n) - G_{ce}(n+a) ≤ W(a,c,e) + ∑_{i∈n} [W(a,c,y_i) + W(a,e,y_i)]` when
`n + a` is feasible. -/
theorem G2_sub_le {n : X → ℕ} {a : X} (ha : n + unit a ∈ lists 2 W) (c e : X) :
    G2 (lists 2 W) c e n - G2 (lists 2 W) c e (n + unit a)
      ≤ Wt W a c e + ∑ y, (n y : ℝ) * (Wt W a c y + Wt W a e y) := by
  have hnn : ∀ y, 0 ≤ Wt W a c y + Wt W a e y :=
    fun y => add_nonneg (Wt_nonneg _ _ _) (Wt_nonneg _ _ _)
  have hR : 0 ≤ Wt W a c e + ∑ y, (n y : ℝ) * (Wt W a c y + Wt W a e y) :=
    add_nonneg (Wt_nonneg _ _ _)
      (Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hnn y))
  have hS0 : 0 ≤ ∑ y, (n y : ℝ) * (Wt W a c y + Wt W a e y) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hnn y)
  unfold G2
  by_cases h1 : n + unit c + unit e ∈ lists 2 W
  · by_cases h2 : n + unit a + unit c + unit e ∈ lists 2 W
    · simp only [h1, h2, ↓reduceIte, sub_self]; exact hR
    · simp only [h1, h2, ↓reduceIte, sub_zero]
      have h2' : n + unit c + unit e + unit a ∉ lists 2 W := by
        have : n + unit c + unit e + unit a = n + unit a + unit c + unit e := by abel
        rw [this]; exact h2
      obtain ⟨e₁, e₂, hu, hW⟩ := core hdiag h1 h2'
      have hW2 : W (unit e₁ + unit e₂ + unit a) := hW
      have hn : ¬ unit e₁ + unit e₂ ≤ n := fun hle => not_mem_of_edge hle (len_unit2 _ _) hW2 ha
      by_cases hc : unit e₁ + unit e₂ ≤ n + unit c
      · obtain ⟨y, huy, hle⟩ := peel_pair hc hn (len_unit2 _ _)
        have hW' : W (tri a c y) := by
          have : tri a c y = unit e₁ + unit e₂ + unit a := by rw [huy]; unfold tri; abel
          rw [this]; exact hW2
        have hy := unit_le_iff.1 hle
        have hy1 : 1 ≤ Wt W a c y + Wt W a e y := by
          rw [Wt_eq_one hW']; linarith [Wt_nonneg (W := W) a e y]
        have := sum_ge_one hnn hy hy1
        linarith [Wt_nonneg (W := W) a c e]
      · obtain ⟨y, huy, hle⟩ := peel_pair hu hc (len_unit2 _ _)
        have hW' : W (tri a e y) := by
          have : tri a e y = unit e₁ + unit e₂ + unit a := by rw [huy]; unfold tri; abel
          rw [this]; exact hW2
        rcases unit_le_add_unit hle with rfl | hpos
        · have : Wt W a y e = 1 := by
            rw [Wt_swap23]; exact Wt_eq_one hW'
          rw [this]; linarith
        · have hy1 : 1 ≤ Wt W a c y + Wt W a e y := by
            rw [Wt_eq_one hW']; linarith [Wt_nonneg (W := W) a c y]
          have := sum_ge_one hnn hpos hy1
          linarith [Wt_nonneg (W := W) a c e]
  · simp only [h1, ↓reduceIte, zero_sub]
    split_ifs <;> linarith

/-- `G_{ce}(n+a+b) ≤ G_{ce}(n+b)`. -/
theorem G2_mono (n : X → ℕ) (a b c e : X) :
    G2 (lists 2 W) c e (n + unit a + unit b) ≤ G2 (lists 2 W) c e (n + unit b) := by
  unfold G2
  by_cases h : n + unit a + unit b + unit c + unit e ∈ lists 2 W
  · have : n + unit b + unit c + unit e ∈ lists 2 W := by
      refine lists_down hdiag _ a ?_
      have e' : n + unit b + unit c + unit e + unit a = n + unit a + unit b + unit c + unit e := by
        abel
      rw [e']; exact h
    simp [h, this]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

end comb

/-! ### The pair sum -/

omit [Fintype X] in
theorem cast_add_unit (m : X → ℕ) (a c : X) :
    (((m + unit a) c : ℕ) : ℝ) = (m c : ℝ) + if c = a then 1 else 0 := by
  by_cases h : c = a
  · subst h; simp [unit]
  · simp [unit, h]

theorem descProd_unit2_real (m : X → ℕ) (c d : X) :
    (descProd m (unit c + unit d) : ℝ) = (m c : ℝ) * m d - if c = d then (m c : ℝ) else 0 := by
  rw [descProd_add_unit, descProd_unit]
  by_cases h : c = d
  · subst h
    simp only [unit, Pi.single_eq_same, ↓reduceIte]
    rcases Nat.eq_zero_or_pos (m c) with h0 | hp
    · simp [h0]
    · push_cast [Nat.cast_sub hp]; ring
  · simp [unit, Ne.symm h, h]
    ring

theorem pairSum_eq (f : X → X → ℝ) (m : X → ℕ) :
    pairSum f m = ∑ c, ∑ d, ((m c : ℝ) * m d - if c = d then (m c : ℝ) else 0) * f c d := by
  unfold pairSum
  simp_rw [descProd_unit2_real]

/-- (i) The second difference of the pair sum is `f(a,b) + f(b,a)`. -/
theorem d2_pairSum (f : X → X → ℝ) (n : X → ℕ) (a b : X) :
    pairSum f (n + unit a + unit b) - pairSum f (n + unit a) - pairSum f (n + unit b)
      + pairSum f n = f a b + f b a := by
  simp only [pairSum_eq, cast_add_unit]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have : ∀ c d, (((n c : ℝ) + (if c = a then 1 else 0) + (if c = b then 1 else 0)) *
        ((n d : ℝ) + (if d = a then 1 else 0) + (if d = b then 1 else 0))
        - (if c = d then (n c : ℝ) + (if c = a then 1 else 0) + (if c = b then 1 else 0)
            else 0)) * f c d
      - (((n c : ℝ) + (if c = a then 1 else 0)) * ((n d : ℝ) + (if d = a then 1 else 0))
        - (if c = d then (n c : ℝ) + (if c = a then 1 else 0) else 0)) * f c d
      - (((n c : ℝ) + (if c = b then 1 else 0)) * ((n d : ℝ) + (if d = b then 1 else 0))
        - (if c = d then (n c : ℝ) + (if c = b then 1 else 0) else 0)) * f c d
      + ((n c : ℝ) * n d - if c = d then (n c : ℝ) else 0) * f c d
      = ((if c = a then 1 else 0) * (if d = b then 1 else 0)
          + (if c = b then 1 else 0) * (if d = a then 1 else 0)) * f c d := by
    intro c d
    by_cases hcd : c = d
    · subst hcd; simp only [↓reduceIte]; ring
    · simp only [hcd, ↓reduceIte]; ring
  simp_rw [this]
  simp [add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']

end

end S6

end Papers.turan_poisson_insertion
