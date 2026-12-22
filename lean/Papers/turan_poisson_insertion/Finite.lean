/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Reduction

/-!
# Finite Turán systems (Corollary 9.1, assuming the main inequality)

Let `H` be an `r`-graph on `n` vertices, `r = ℓ + 1`, with independence number at most `a`.
Use the vertices as labels with the uniform law `x ≡ 1/n`, and let `W` equal one on (the count
vectors of) the edges of `H` and on all count vectors with a repeated label. Then

* `Amax_hpat_le`: a feasible list has length at most `a`;
* `pmass_hpat_le`: `p ≤ (r! |H| + n^r - (n)_r) / n^r`;
* `corollary_9_1`: if `c ≤ A^ℓ p` for every regular pattern (the main inequality), then
  `|H| ≥ n^r / r! · (c / a^ℓ - 1 + (n)_r / n^r)`.
-/

namespace Papers.turan_poisson_insertion

open Finset Function

public section

/-! ### Sub-lists of every intermediate length -/

section between

variable {X : Type*} [Fintype X]

theorem exists_between_len {b n : X → ℕ} (d : ℕ) (hb : b ≤ n) (hd : len b + d ≤ len n) :
    ∃ m, b ≤ m ∧ m ≤ n ∧ len m = len b + d := by
  classical
  induction d with
  | zero => exact ⟨b, le_rfl, hb, rfl⟩
  | succ d ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih (by omega)
    have : ∃ i, m i < n i := by
      by_contra h
      push Not at h
      have he : m = n := le_antisymm h2 h
      rw [he] at h3
      omega
    obtain ⟨i, hi⟩ := this
    refine ⟨m + unit i, h1.trans fun j => Nat.le_add_right _ _, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp [unit]; omega
      · simpa [unit, Pi.single_apply, hj] using h2 j
    · rw [len_add, len_unit, h3]
      omega

end between

/-! ### The pattern of a hypergraph -/

variable {n : ℕ}

/-- The indicator count vector of a vertex set. -/
@[expose] def ind (e : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ e then 1 else 0

/-- The pattern of `H`: one on the edges of `H` and on lists with a repeated label. -/
@[expose] def hpat (H : Finset (Finset (Fin n))) (m : Fin n → ℕ) : Prop :=
  (∃ i, 2 ≤ m i) ∨ ∃ e ∈ H, m = ind e

theorem len_ind (e : Finset (Fin n)) : len (ind e) = e.card := by
  simp [len, ind]

theorem hpat_diag (H : Finset (Finset (Fin n))) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ i, hpat H (Pi.single i (ℓ + 1)) :=
  fun i => Or.inl ⟨i, by simp only [Pi.single_eq_same]; omega⟩

/-- **The independence bound**: every feasible list has length at most `a`. -/
theorem Amax_hpat_le (H : Finset (Finset (Fin n))) {ℓ a : ℕ}
    (hH : ∀ e ∈ H, e.card = ℓ + 1)
    (hind : ∀ S : Finset (Fin n), S.card = a + 1 → ∃ e ∈ H, e ⊆ S)
    (hℓa : ℓ ≤ a) (hℓ : 1 ≤ ℓ) : Amax ℓ (hpat H) ≤ a := by
  have hdiag := hpat_diag H hℓ
  refine Finset.sup_le fun m hm => ?_
  rw [mem_lists hdiag] at hm
  by_contra hlt
  push Not at hlt
  by_cases h2 : ∃ i, 2 ≤ m i
  · obtain ⟨i, hi⟩ := h2
    have hb : (Pi.single i 2 : Fin n → ℕ) ≤ m := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simp [hj]
    have hlb : len (Pi.single i 2 : Fin n → ℕ) = 2 := by simp [len]
    obtain ⟨m', h1, h2, h3⟩ := exists_between_len (ℓ - 1) hb (by rw [hlb]; omega)
    refine hm m' h2 (by rw [h3, hlb]; omega) (Or.inl ⟨i, ?_⟩)
    have := h1 i
    simpa using this
  · push Not at h2
    have hlen : len m = (univ.filter fun i => m i ≠ 0).card := by
      unfold len
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h2 i
      split_ifs with h <;> omega
    obtain ⟨S', hS'S, hS'⟩ :=
      Finset.exists_subset_card_eq (s := univ.filter fun i => m i ≠ 0) (n := a + 1) (by omega)
    obtain ⟨e, he, heS⟩ := hind S' hS'
    refine hm (ind e) (fun i => ?_) ?_ (Or.inr ⟨e, he, rfl⟩)
    · unfold ind
      split_ifs with hi
      · have := (Finset.mem_filter.1 (hS'S (heS hi))).2
        exact Nat.one_le_iff_ne_zero.2 this
      · exact Nat.zero_le _
    · rw [len_ind, hH e he]

/-! ### Counting ordered tuples -/

section count

variable {k : ℕ}

theorem cnt_eq_card (y : Fin k → Fin n) (i : Fin n) :
    cnt y i = (univ.filter fun j => y j = i).card := by
  simp only [cnt]
  rw [Finset.card_filter]

theorem cnt_le_one {y : Fin k → Fin n} (hy : Injective y) (i : Fin n) : cnt y i ≤ 1 := by
  rw [cnt_eq_card]
  refine Finset.card_le_one.2 fun a ha b hb => hy ?_
  rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]

theorem image_eq_of_cnt_eq {y : Fin k → Fin n} {e : Finset (Fin n)} (h : cnt y = ind e) :
    univ.image y = e := by
  ext i
  have hi := congrFun h i
  rw [cnt_eq_card] at hi
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩
    by_contra he
    have h0 : ind e (y j) = 0 := by simp [ind, he]
    have hpos : 0 < (univ.filter fun j' => y j' = y j).card :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    omega
  · intro he
    have h1 : ind e i = 1 := by simp [ind, he]
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < (univ.filter fun j => y j = i).card)
    exact ⟨j, mem_univ _, (Finset.mem_filter.1 hj).2⟩

theorem hpat_inj {H : Finset (Finset (Fin n))} {y : Fin k → Fin n} (hy : Injective y)
    (h : hpat H (cnt y)) : ∃ e ∈ H, univ.image y = e := by
  rcases h with ⟨i, hi⟩ | ⟨e, he, hce⟩
  · have := cnt_le_one hy i
    omega
  · exact ⟨e, he, image_eq_of_cnt_eq hce⟩

open Classical in
/-- At most `k!` injective tuples enumerate a given `k`-set. -/
theorem card_fiber_le (e : Finset (Fin n)) (he : e.card = k) :
    (univ.filter fun y : Fin k → Fin n => Injective y ∧ univ.image y = e).card
      ≤ k.factorial := by
  have hsub : (univ.filter fun y : Fin k → Fin n => Injective y ∧ univ.image y = e)
      ⊆ (univ : Finset (Fin k ↪ e)).image (fun f j => (f j).1) := by
    intro y hy
    obtain ⟨-, hinj, himg⟩ := Finset.mem_filter.1 hy
    have hmem : ∀ j, y j ∈ e := fun j => by
      rw [← himg]
      exact Finset.mem_image_of_mem y (mem_univ j)
    rw [Finset.mem_image]
    exact ⟨⟨fun j => ⟨y j, hmem j⟩, fun a b h => hinj (congrArg Subtype.val h)⟩, mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, he, Fintype.card_fin,
    Nat.descFactorial_self]

end count

variable {ℓ : ℕ}

open Classical in
theorem card_inj_hpat_le (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = ℓ + 1) :
    (univ.filter fun y : Fin (ℓ + 1) → Fin n => Injective y ∧ hpat H (cnt y)).card
      ≤ (ℓ + 1).factorial * H.card := by
  have hsub : (univ.filter fun y : Fin (ℓ + 1) → Fin n => Injective y ∧ hpat H (cnt y))
      ⊆ H.biUnion fun e => univ.filter fun y => Injective y ∧ univ.image y = e := by
    intro y hy
    have hy := (Finset.mem_filter.1 hy).2
    obtain ⟨e, he, himg⟩ := hpat_inj hy.1 hy.2
    rw [Finset.mem_biUnion]
    exact ⟨e, he, Finset.mem_filter.2 ⟨mem_univ _, hy.1, himg⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ e ∈ H, (univ.filter fun y : Fin (ℓ + 1) → Fin n => Injective y ∧ univ.image y = e).card
      ≤ ∑ _e ∈ H, (ℓ + 1).factorial := Finset.sum_le_sum fun e he => card_fiber_le e (hH e he)
    _ = (ℓ + 1).factorial * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- Tuples carrying the pattern: non-injective tuples plus `r!` tuples per edge. -/
theorem card_hpat_le (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = ℓ + 1) :
    (univ.filter fun y : Fin (ℓ + 1) → Fin n => hpat H (cnt y)).card + n.descFactorial (ℓ + 1)
      ≤ n ^ (ℓ + 1) + (ℓ + 1).factorial * H.card := by
  have hI : (univ.filter fun y : Fin (ℓ + 1) → Fin n => Injective y).card
      = n.descFactorial (ℓ + 1) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hNI := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (ℓ + 1) → Fin n)))
    (fun y => Injective y)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hNI
  have hB := card_inj_hpat_le H hH
  have hsub : (univ.filter fun y : Fin (ℓ + 1) → Fin n => hpat H (cnt y))
      ⊆ (univ.filter fun y : Fin (ℓ + 1) → Fin n => ¬ Injective y)
        ∪ univ.filter fun y => Injective y ∧ hpat H (cnt y) := by
    intro y hy
    have hy := (Finset.mem_filter.1 hy).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : Injective y
    · exact Or.inr ⟨mem_univ _, h, hy⟩
    · exact Or.inl ⟨mem_univ _, h⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

open Classical in
theorem pmass_uniform (W : (Fin n → ℕ) → Prop) :
    pmass ℓ W (fun _ => (1 : ℝ) / n)
      = ((univ.filter fun y : Fin (ℓ + 1) → Fin n => W (cnt y)).card : ℝ) / (n : ℝ) ^ (ℓ + 1) := by
  unfold pmass
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_boole, one_div, inv_pow, div_eq_mul_inv, mul_comm]

/-- **The edge mass of `hpat H`**: `p ≤ (r! |H| + n^r - (n)_r) / n^r`. -/
theorem pmass_hpat_le (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = ℓ + 1) :
    pmass ℓ (hpat H) (fun _ => (1 : ℝ) / n)
      ≤ (((ℓ + 1).factorial : ℝ) * H.card + (n : ℝ) ^ (ℓ + 1) - n.descFactorial (ℓ + 1))
        / (n : ℝ) ^ (ℓ + 1) := by
  classical
  rw [pmass_uniform]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := card_hpat_le H hH
  have h' : ((univ.filter fun y : Fin (ℓ + 1) → Fin n => hpat H (cnt y)).card : ℝ)
      + n.descFactorial (ℓ + 1) ≤ (n : ℝ) ^ (ℓ + 1) + (ℓ + 1).factorial * H.card := by
    exact_mod_cast h
  linarith

theorem pmass_nonneg' {Y : Type*} [Fintype Y] [DecidableEq Y] (W : (Y → ℕ) → Prop)
    (x : Y → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ pmass ℓ W x := by
  classical
  unfold pmass
  exact Finset.sum_nonneg fun y _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => hx _) (by split_ifs <;> norm_num)

/-- **Corollary 9.1**, with the main inequality `c ≤ A^ℓ p` (for regular patterns with a law
of full support) as the hypothesis `hmain`. -/
theorem corollary_9_1 (ℓ a n : ℕ) (c : ℝ)
    (hmain : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (W : (Y → ℕ) → Prop) (x : Y → ℝ),
      (∀ i, W (Pi.single i (ℓ + 1))) → (∀ i, 0 < x i) → ∑ i, x i = 1 → Regular ℓ W x →
        c ≤ (Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x)
    (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = ℓ + 1)
    (hind : ∀ S : Finset (Fin n), S.card = a + 1 → ∃ e ∈ H, e ⊆ S)
    (hℓa : ℓ ≤ a) (hℓ : 1 ≤ ℓ) (hn : 0 < n) :
    (H.card : ℝ) ≥ (n : ℝ) ^ (ℓ + 1) / (ℓ + 1).factorial *
      (c / (a : ℝ) ^ ℓ - 1 + (n.descFactorial (ℓ + 1) : ℝ) / (n : ℝ) ^ (ℓ + 1)) := by
  have hdiag := hpat_diag H hℓ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : ∀ i : Fin n, 0 ≤ (fun _ => (1 : ℝ) / n) i := fun _ => by positivity
  have hsum : ∑ i : Fin n, (fun _ => (1 : ℝ) / n) i = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨T, _, _, W', x', hd', hx', hs', hreg, hA, hp⟩ :=
    reduction_regular (Fin n) ℓ (hpat H) hdiag _ hx0 hsum
  have hc := hmain T W' x' hd' hx' hs' hreg
  have hp0 : 0 ≤ pmass ℓ W' x' := pmass_nonneg' W' x' fun i => (hx' i).le
  have hAa : (Amax ℓ W' : ℝ) ≤ a := by
    exact_mod_cast hA.trans (Amax_hpat_le H hH hind hℓa hℓ)
  have hc2 : c ≤ (a : ℝ) ^ ℓ * pmass ℓ (hpat H) (fun _ => (1 : ℝ) / n) :=
    hc.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hAa ℓ) hp hp0 (by positivity))
  have hbound := pmass_hpat_le H hH (n := n) (ℓ := ℓ)
  have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hN : (0 : ℝ) < (n : ℝ) ^ (ℓ + 1) := by positivity
  have hF : (0 : ℝ) < (ℓ + 1).factorial := by positivity
  have h3 : c / (a : ℝ) ^ ℓ ≤ (((ℓ + 1).factorial : ℝ) * H.card + (n : ℝ) ^ (ℓ + 1)
      - n.descFactorial (ℓ + 1)) / (n : ℝ) ^ (ℓ + 1) :=
    ((div_le_iff₀' (by positivity)).2 hc2).trans hbound
  have h4 := (le_div_iff₀ hN).1 h3
  rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hF]
  have e : (n : ℝ) ^ (ℓ + 1) * (c / (a : ℝ) ^ ℓ - 1 + (n.descFactorial (ℓ + 1) : ℝ)
      / (n : ℝ) ^ (ℓ + 1)) = c / (a : ℝ) ^ ℓ * (n : ℝ) ^ (ℓ + 1) - (n : ℝ) ^ (ℓ + 1)
        + n.descFactorial (ℓ + 1) := by
    field_simp
  rw [e]
  linarith

end

end Papers.turan_poisson_insertion
