/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Section 6: the pointwise inequality (6.4) on the link graph

Fix the positions `P` of a realized list and a root. The link is a symmetric irreflexive
relation `E` on `P` (the link edges), and `fw i j = f(y_i, y_j) ∈ [0, τ]`. A set `T` of
positions is a cover if every link edge meets it; deleting `T` makes the root insertable
exactly when `T` is a cover. With

* `d' = 2 · 1_fail - #repairs` (`dpos`), where a repair is a position `i` with `{i}` a cover;
* `P' = ∑_{i ≠ j} f_{ij} (1[∅ cov] - 1[{i} cov] - 1[{j} cov] + 1[{i,j} cov])` (`Ppos`), the
  signed sum of `f` times the backward second difference of the insertability of the root;
* `F' = ∑_{ordered link edges} f` if at most three positions are incident to link edges, and
  `F' = 0` otherwise (`Fpos`);
* `D` the event of two disjoint link edges (`Dpos`),

`pointwise_graph` proves (6.4): `d' - 2 η P' ≥ 2 (1 - 8 τ η) 1_D + 2 η F'` for `η ≥ 0`,
`12 τ η ≤ 1`. The proof follows the case table of the text (empty link, single edge, star
with a repair, and links without a repair: a triangle or two disjoint edges).
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

/-- The indicator of a proposition, as a real number. -/
@[expose] noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem ind_of {p : Prop} (h : p) : ind p = 1 := by unfold ind; simp [h]

theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; simp [h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p
  · rw [ind_of h]; norm_num
  · rw [ind_of_not h]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_of h]
  · rw [ind_of_not h]; norm_num

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  by_cases hp : p
  · rw [ind_of hp, ind_of (h.1 hp)]
  · rw [ind_of_not hp, ind_of_not (fun hq => hp (h.2 hq))]

variable {P : Type*} [Fintype P] [DecidableEq P]
variable (E : P → P → Prop) (fw : P → P → ℝ)

/-- `T` is a vertex cover of the link. -/
@[expose] def cov (T : Finset P) : Prop := ∀ i j, E i j → i ∈ T ∨ j ∈ T

/-- The backward second difference `1[∅] - 1[{i}] - 1[{j}] + 1[{i,j}]` of cover indicators. -/
@[expose] noncomputable def bpair (i j : P) : ℝ :=
  ind (cov E ∅) - ind (cov E {i}) - ind (cov E {j}) + ind (cov E {i, j})

/-- `P' = ∑_{i ≠ j} f_{ij} · bpair(i, j)`. -/
@[expose] noncomputable def Ppos : ℝ := ∑ i, ∑ j, if i ≠ j then fw i j * bpair E i j else 0

/-- The number of repairs. -/
@[expose] noncomputable def reps : ℝ := ∑ i, ind (¬ cov E ∅ ∧ cov E {i})

/-- `d' = 2 · 1_fail - #repairs`. -/
@[expose] noncomputable def dpos : ℝ := 2 * ind (¬ cov E ∅) - reps E

/-- Two disjoint link edges. -/
@[expose] def Dpos : Prop := ∃ i j k l, E i j ∧ E k l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

open Classical in
/-- The number of positions incident to link edges. -/
@[expose] noncomputable def incCard : ℕ := (univ.filter fun i => ∃ j, E i j).card

open Classical in
/-- The sum of `f` over ordered link edges. -/
@[expose] noncomputable def Fall : ℝ := ∑ i, ∑ j, if E i j then fw i j else 0

/-- `F'`: `Fall` if at most three positions are incident to link edges, `0` otherwise. -/
@[expose] noncomputable def Fpos : ℝ := by
  classical exact if incCard E ≤ 3 then Fall E fw else 0

variable {E fw}

/-! ### Counting lemmas -/

omit [DecidableEq P] in
theorem sum_le_card {t : P → P → ℝ} {τ : ℝ} (A : Finset (P × P))
    (h : ∀ i j, t i j ≤ τ * ind ((i, j) ∈ A)) : ∑ i, ∑ j, t i j ≤ τ * A.card := by
  classical
  calc ∑ i, ∑ j, t i j ≤ ∑ i, ∑ j, τ * ind ((i, j) ∈ A) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ∑ p : P × P, τ * ind (p ∈ A) := by rw [← Fintype.sum_prod_type']
    _ = τ * A.card := by
        rw [← Finset.mul_sum]
        congr 1
        have : ∀ p : P × P, ind (p ∈ A) = if p ∈ A then 1 else 0 := fun p => by
          unfold ind; congr
        simp_rw [this]
        rw [Finset.sum_boole]
        congr 2
        ext p; simp

omit [DecidableEq P] in
theorem sum_two {t : P → P → ℝ} {u v : P} (huv : u ≠ v)
    (h : ∀ i j, ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) → t i j ≤ 0) :
    ∑ i, ∑ j, t i j ≤ t u v + t v u := by
  classical
  rw [← Fintype.sum_prod_type' t]
  have key := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : P × P => -(t p.1 p.2))
    (Finset.subset_univ ({(u, v), (v, u)} : Finset (P × P))) (fun p _ hp => by
      obtain ⟨i, j⟩ := p
      have : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at hp
      linarith [h i j this])
  have hne : (u, v) ≠ (v, u) := by simp [huv]
  rw [Finset.sum_pair hne, Finset.sum_neg_distrib] at key
  linarith

omit [Fintype P] in
theorem card_list_le (l : List (P × P)) : l.toFinset.card ≤ l.length := List.toFinset_card_le l


/-! ### Membership in small sets of ordered pairs -/

section mem

variable {Q : Type*} [DecidableEq Q]

theorem mem_star2 {u v w i j : Q} (hiu : i ≠ u) (hju : j ≠ u) (hwv : w ≠ v) (hij : i ≠ j)
    (h1 : i = u ∨ j = u ∨ i = v ∨ j = v) (h2 : i = u ∨ j = u ∨ i = w ∨ j = w) :
    (i, j) ∈ [(v, w), (w, v)].toFinset := by
  rw [List.mem_toFinset]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases h1 with h | h | h | h <;> rcases h2 with h' | h' | h' | h' <;> subst_vars <;> tauto

theorem mem_star4 {u v w i j : Q} (hij : i ≠ j) (hs : i = u ∨ j = u)
    (hi : i = u ∨ i = v ∨ i = w) (hj : j = u ∨ j = v ∨ j = w) :
    (i, j) ∈ [(u, v), (v, u), (u, w), (w, u)].toFinset := by
  rw [List.mem_toFinset]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hs with h | h <;> rcases hi with h' | h' | h' <;> rcases hj with h'' | h'' | h'' <;>
    subst_vars <;> tauto

theorem mem_oct {u v a₁ b₁ a₂ b₂ i j : Q} (ha₁ : a₁ ≠ u) (hb₁ : b₁ ≠ u) (ha₂ : a₂ ≠ v)
    (hb₂ : b₂ ≠ v) (c0 : i = u ∨ j = u ∨ i = v ∨ j = v)
    (c1 : i = a₁ ∨ j = a₁ ∨ i = b₁ ∨ j = b₁) (c2 : i = a₂ ∨ j = a₂ ∨ i = b₂ ∨ j = b₂) :
    (i, j) ∈ [(u, a₁), (u, b₁), (v, a₂), (v, b₂), (a₁, u), (b₁, u), (a₂, v),
      (b₂, v)].toFinset := by
  rw [List.mem_toFinset]
  rcases c0 with h | h | h | h
  · rcases c1 with h' | h' | h' | h'
    · exact absurd (h'.symm.trans h) ha₁
    · subst h; subst h'; simp
    · exact absurd (h'.symm.trans h) hb₁
    · subst h; subst h'; simp
  · rcases c1 with h' | h' | h' | h'
    · subst h; subst h'; simp
    · exact absurd (h'.symm.trans h) ha₁
    · subst h; subst h'; simp
    · exact absurd (h'.symm.trans h) hb₁
  · rcases c2 with h' | h' | h' | h'
    · exact absurd (h'.symm.trans h) ha₂
    · subst h; subst h'; simp
    · exact absurd (h'.symm.trans h) hb₂
    · subst h; subst h'; simp
  · rcases c2 with h' | h' | h' | h'
    · subst h; subst h'; simp
    · exact absurd (h'.symm.trans h) ha₂
    · subst h; subst h'; simp
    · exact absurd (h'.symm.trans h) hb₂

theorem mem_tri {u v w i j : Q} (hij : i ≠ j) (hi : i = u ∨ i = v ∨ i = w)
    (hj : j = u ∨ j = v ∨ j = w) :
    (i, j) ∈ [(u, v), (v, u), (u, w), (w, u), (v, w), (w, v)].toFinset := by
  rw [List.mem_toFinset]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hi with h | h | h <;> rcases hj with h' | h' | h' <;> subst_vars <;> tauto

omit [DecidableEq Q] in
theorem swap4 {a b i j : Q} (h : a = i ∨ a = j ∨ b = i ∨ b = j) :
    i = a ∨ j = a ∨ i = b ∨ j = b := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

omit [DecidableEq Q] in
theorem swapij {a b i j : Q} (h : i = a ∨ j = a ∨ i = b ∨ j = b) :
    j = a ∨ i = a ∨ j = b ∨ i = b := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

omit [DecidableEq Q] in
theorem tri_left {u v w i j : Q} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (c1 : i = u ∨ j = u ∨ i = v ∨ j = v) (c2 : i = v ∨ j = v ∨ i = w ∨ j = w)
    (c3 : i = u ∨ j = u ∨ i = w ∨ j = w) : i = u ∨ i = v ∨ i = w := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have d1 : j = u ∨ j = v := by
    rcases c1 with h | h | h | h
    exacts [absurd h h1, Or.inl h, absurd h h2, Or.inr h]
  have d2 : j = v ∨ j = w := by
    rcases c2 with h | h | h | h
    exacts [absurd h h2, Or.inl h, absurd h h3, Or.inr h]
  have d3 : j = u ∨ j = w := by
    rcases c3 with h | h | h | h
    exacts [absurd h h1, Or.inl h, absurd h h3, Or.inr h]
  rcases d1 with rfl | rfl <;> rcases d2 with h' | h' <;> rcases d3 with h'' | h'' <;> simp_all

end mem

/-! ### General facts on a failing root -/

section facts

variable (hsymm : ∀ i j, E i j → E j i) (hirr : ∀ i, ¬ E i i)

omit [Fintype P] [DecidableEq P] in
theorem cov_mono {T T' : Finset P} (h : T ⊆ T') (hT : cov E T) : cov E T' :=
  fun i j hij => (hT i j hij).imp (fun hi => h hi) (fun hj => h hj)

omit [Fintype P] [DecidableEq P] in
theorem cov_single_iff (i : P) : cov E {i} ↔ ∀ a b, E a b → a = i ∨ b = i := by
  unfold cov; simp

omit [Fintype P] in
theorem cov_pair_iff (i j : P) :
    cov E {i, j} ↔ ∀ a b, E a b → a = i ∨ a = j ∨ b = i ∨ b = j := by
  unfold cov
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h a b hab; rcases h a b hab with h | h <;> tauto
  · intro h a b hab; rcases h a b hab with h | h | h | h <;> tauto

omit [Fintype P] in
theorem bpair_le (hf : ¬ cov E ∅) (i j : P) :
    bpair E i j ≤ ind (¬ cov E {i} ∧ ¬ cov E {j} ∧ cov E {i, j}) := by
  unfold bpair
  rw [ind_of_not hf]
  by_cases h1 : cov E {i}
  · rw [ind_of h1, ind_of (cov_mono (T' := {i, j}) (by simp) h1),
      ind_of_not (p := ¬ cov E {i} ∧ ¬ cov E {j} ∧ cov E {i, j}) (fun h => h.1 h1)]
    linarith [ind_nonneg (cov E {j})]
  · by_cases h2 : cov E {j}
    · rw [ind_of_not h1, ind_of h2, ind_of (cov_mono (T' := {i, j}) (by simp) h2),
        ind_of_not (p := ¬ cov E {i} ∧ ¬ cov E {j} ∧ cov E {i, j}) (fun h => h.2.1 h2)]
      norm_num
    · rw [ind_of_not h1, ind_of_not h2]
      by_cases h3 : cov E {i, j}
      · rw [ind_of h3, ind_of ⟨h1, h2, h3⟩]; norm_num
      · rw [ind_of_not h3, ind_of_not (fun h => h3 h.2.2)]; norm_num

omit [DecidableEq P] in
theorem reps_eq (hf : ¬ cov E ∅) (R : Finset P) (hR : ∀ i, cov E {i} ↔ i ∈ R) :
    reps E = R.card := by
  classical
  unfold reps
  have : ∀ i, ind (¬ cov E ∅ ∧ cov E {i}) = if i ∈ R then 1 else 0 := by
    intro i
    by_cases h : i ∈ R
    · rw [ind_of ⟨hf, (hR i).2 h⟩]; simp [h]
    · rw [ind_of_not (fun h' => h ((hR i).1 h'.2))]; simp [h]
  simp_rw [this]
  rw [Finset.sum_boole]
  congr 2
  ext i; simp

omit [DecidableEq P] in
theorem Fall_nonneg (hf0 : ∀ i j, 0 ≤ fw i j) : 0 ≤ Fall E fw := by
  classical
  unfold Fall
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> simp [hf0]

omit [DecidableEq P] in
theorem Fpos_le (hf0 : ∀ i j, 0 ≤ fw i j) : Fpos E fw ≤ Fall E fw := by
  classical
  unfold Fpos
  split_ifs
  · exact le_rfl
  · exact Fall_nonneg hf0

omit [DecidableEq P] in
theorem Fpos_nonneg (hf0 : ∀ i j, 0 ≤ fw i j) : 0 ≤ Fpos E fw := by
  classical
  unfold Fpos
  split_ifs
  · exact Fall_nonneg hf0
  · exact le_rfl

/-- The `P'` terms are bounded by `τ` on two-point covers without repairs. -/
theorem Ppos_le_card {τ : ℝ} (hτ : 0 ≤ τ) (hf0 : ∀ i j, 0 ≤ fw i j) (hfτ : ∀ i j, fw i j ≤ τ)
    (hf : ¬ cov E ∅) (A : Finset (P × P))
    (hA : ∀ i j, i ≠ j → ¬ cov E {i} → ¬ cov E {j} → cov E {i, j} → (i, j) ∈ A) :
    Ppos E fw ≤ τ * A.card := by
  unfold Ppos
  refine sum_le_card A fun i j => ?_
  split_ifs with hij
  · have hb := bpair_le hf i j
    by_cases hc : ¬ cov E {i} ∧ ¬ cov E {j} ∧ cov E {i, j}
    · rw [ind_of (hA i j hij hc.1 hc.2.1 hc.2.2)]
      rw [ind_of hc] at hb
      have := hfτ i j
      have := hf0 i j
      nlinarith
    · rw [ind_of_not hc] at hb
      have := hf0 i j
      have := mul_le_mul_of_nonneg_left hb (hf0 i j)
      nlinarith [ind_nonneg ((i, j) ∈ A)]
  · exact mul_nonneg hτ (ind_nonneg _)

omit [DecidableEq P] in
theorem incCard_ge_four {i j k l : P} (hi : ∃ m, E i m) (hj : ∃ m, E j m) (hk : ∃ m, E k m)
    (hl : ∃ m, E l m) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) : ¬ incCard E ≤ 3 := by
  classical
  intro h
  unfold incCard at h
  have hsub : ({i, j, k, l} : Finset P) ⊆ univ.filter fun i => ∃ j, E i j := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hm with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({i, j, k, l} : Finset P).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
      Finset.card_insert_of_notMem (by simp [hjk, hjl]),
      Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
  have h' := Finset.card_le_card hsub
  rw [h4] at h'
  omega

omit [DecidableEq P] in
/-- If at most three positions are incident to link edges and three distinct ones are, then
every incident position is one of them. -/
theorem inc_three {u v w : P} (h : incCard E ≤ 3) (hu : ∃ m, E u m) (hv : ∃ m, E v m)
    (hw : ∃ m, E w m) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {i : P} (hi : ∃ m, E i m) :
    i = u ∨ i = v ∨ i = w := by
  by_contra hne
  push Not at hne
  exact incCard_ge_four hu hv hw hi huv huw hne.1.symm hvw hne.2.1.symm hne.2.2.symm h

end facts

/-! ### The cases of the table -/

section cases

variable (hsymm : ∀ i j, E i j → E j i) (hirr : ∀ i, ¬ E i i)
  (hf0 : ∀ i j, 0 ≤ fw i j) (hfsym : ∀ i j, fw i j = fw j i) {τ η : ℝ} (hτ : 0 ≤ τ)
  (hfτ : ∀ i j, fw i j ≤ τ) (hη : 0 ≤ η) (hτη : 12 * τ * η ≤ 1)
include hsymm hirr hf0 hfsym hτ hfτ hη hτη

omit hsymm hirr hfsym hτ hfτ hη hτη in
/-- The empty link. -/
theorem case_empty (hc : cov E ∅) :
    2 * (1 - 8 * τ * η) * ind (Dpos E) + 2 * η * Fpos E fw ≤ dpos E - 2 * η * Ppos E fw := by
  classical
  have hno : ∀ i j, ¬ E i j := fun i j h => by simpa using hc i j h
  have hD : ¬ Dpos E := fun ⟨i, j, _, _, h, _⟩ => hno i j h
  have hall : ∀ T, cov E T := fun T => cov_mono (Finset.empty_subset T) hc
  have hP : Ppos E fw = 0 := by
    unfold Ppos bpair
    simp [ind_of (hall _)]
  have hF : Fall E fw = 0 := by unfold Fall; simp [hno]
  have hF' : Fpos E fw = 0 := le_antisymm (hF ▸ Fpos_le hf0) (Fpos_nonneg hf0)
  have hr : reps E = 0 := by
    unfold reps; simp [ind_of_not (fun h : ¬ cov E ∅ ∧ _ => h.1 hc)]
  unfold dpos
  rw [hP, hF', hr, ind_of_not hD, ind_of_not (not_not_intro hc)]
  norm_num

omit hτ hfτ hτη in
/-- A single link edge `{u, v}`: both endpoints are repairs. -/
theorem case_edge {u v : P} (huv : E u v) (hu : cov E {u}) (hv : cov E {v}) :
    2 * (1 - 8 * τ * η) * ind (Dpos E) + 2 * η * Fpos E fw ≤ dpos E - 2 * η * Ppos E fw := by
  classical
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  have hf : ¬ cov E ∅ := fun h => by simpa using h u v huv
  have hedge : ∀ i j, E i j → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    intro i j hij
    have h1 := (cov_single_iff u).1 hu i j hij
    have h2 := (cov_single_iff v).1 hv i j hij
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hne
  have hR : ∀ i, cov E {i} ↔ i ∈ ({u, v} : Finset P) := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases (cov_single_iff i).1 h u v huv with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.symm
    · rintro (rfl | rfl) <;> assumption
  have hreps : reps E = 2 := by
    rw [reps_eq hf _ hR, Finset.card_pair hne]; norm_num
  have hD : ¬ Dpos E := by
    rintro ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl⟩
    rcases hedge i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hedge k l hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  -- `P' ≤ -2 f(u, v)`
  have hP : Ppos E fw ≤ -(fw u v) - fw v u := by
    unfold Ppos
    have hb : ∀ i j, i ≠ j → bpair E i j ≤ 0 := by
      intro i j hij
      have := bpair_le hf i j
      have : ¬ (¬ cov E {i} ∧ ¬ cov E {j} ∧ cov E {i, j}) := by
        rintro ⟨h1, h2, h3⟩
        rcases (cov_pair_iff i j).1 h3 u v huv with h | h | h | h
        · exact h1 (h ▸ hu)
        · exact h2 (h ▸ hu)
        · exact h1 (h ▸ hv)
        · exact h2 (h ▸ hv)
      rw [ind_of_not this] at *
      linarith
    have huv' : bpair E u v = -1 := by
      unfold bpair
      rw [ind_of_not hf, ind_of hu, ind_of hv, ind_of (cov_mono (by simp) hu)]
      norm_num
    have hvu' : bpair E v u = -1 := by
      unfold bpair
      rw [ind_of_not hf, ind_of hu, ind_of hv, ind_of (cov_mono (by simp) hu)]
      norm_num
    refine (sum_two hne fun i j _ => ?_).trans (le_of_eq ?_)
    · split_ifs with hij
      · exact mul_nonpos_of_nonneg_of_nonpos (hf0 i j) (hb i j hij)
      · exact le_rfl
    · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, Ne.symm hne, huv', hvu']
      ring
  -- `F' ≤ 2 f(u, v)`
  have hF : Fall E fw ≤ fw u v + fw v u := by
    unfold Fall
    refine (sum_two hne fun i j hn => ?_).trans (le_of_eq ?_)
    · have : ¬ E i j := fun h => hn (hedge i j h)
      simp [this]
    · simp [huv, hsymm u v huv]
  unfold dpos
  rw [hreps, ind_of_not hD, ind_of hf]
  have := Fpos_le (E := E) hf0
  rw [hfsym v u] at hP hF
  nlinarith

omit hfsym in
/-- A star centred at the repair `u` (two adjacent edges, or a star with more leaves). -/
theorem case_star {u v : P} (huv : E u v) (hu : cov E {u}) (hv : ¬ cov E {v}) :
    2 * (1 - 8 * τ * η) * ind (Dpos E) + 2 * η * Fpos E fw ≤ dpos E - 2 * η * Ppos E fw := by
  classical
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  have hf : ¬ cov E ∅ := fun h => by simpa using h u v huv
  have hstar : ∀ i j, E i j → i = u ∨ j = u := (cov_single_iff u).1 hu
  -- a second leaf `w`
  obtain ⟨w, huw, hwv⟩ : ∃ w, E u w ∧ w ≠ v := by
    rw [cov_single_iff] at hv
    push Not at hv
    obtain ⟨a, b, hab, ha, hb⟩ := hv
    rcases hstar a b hab with rfl | rfl
    · exact ⟨b, hab, hb⟩
    · exact ⟨a, hsymm a _ hab, ha⟩
  have hwu : w ≠ u := fun h => hirr u (h ▸ huw)
  have hR : ∀ i, cov E {i} ↔ i ∈ ({u} : Finset P) := by
    intro i
    simp only [Finset.mem_singleton]
    constructor
    · intro h
      rcases (cov_single_iff i).1 h u v huv with h' | h'
      · exact h'.symm
      · exact absurd (h' ▸ h) hv
    · rintro rfl; exact hu
  have hreps : reps E = 1 := by rw [reps_eq hf _ hR, Finset.card_singleton]; norm_num
  have hD : ¬ Dpos E := by
    rintro ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl⟩
    rcases hstar i j hij with rfl | rfl <;> rcases hstar k l hkl with h | h <;> tauto
  -- `P' ≤ 2 τ`
  have hP : Ppos E fw ≤ τ * 2 := by
    have := Ppos_le_card hτ hf0 hfτ hf ([(v, w), (w, v)].toFinset) (fun i j hij hi hj hc => ?_)
    · exact this.trans (mul_le_mul_of_nonneg_left (by
        have := card_list_le [(v, w), (w, v)]; simp only [List.length] at this
        exact_mod_cast this) hτ)
    · have hiu : i ≠ u := fun h => hi (h ▸ hu)
      have hju : j ≠ u := fun h => hj (h ▸ hu)
      exact mem_star2 hiu hju hwv hij (swap4 ((cov_pair_iff i j).1 hc u v huv))
        (swap4 ((cov_pair_iff i j).1 hc u w huw))
  -- `F' ≤ 4 τ`
  have hF : Fpos E fw ≤ τ * 4 := by
    unfold Fpos
    split_ifs with hc
    · have hin := fun {i : P} (hi : ∃ m, E i m) =>
        inc_three hc ⟨v, huv⟩ ⟨u, hsymm _ _ huv⟩ ⟨u, hsymm _ _ huw⟩ hne (Ne.symm hwu) hwv.symm hi
      have := sum_le_card (t := fun i j => if E i j then fw i j else 0) (τ := τ)
        ([(u, v), (v, u), (u, w), (w, u)].toFinset) (fun i j => ?_)
      · unfold Fall
        refine this.trans (mul_le_mul_of_nonneg_left ?_ hτ)
        have := card_list_le [(u, v), (v, u), (u, w), (w, u)]
        simp only [List.length] at this
        exact_mod_cast this
      · split_ifs with hij
        · rw [ind_of]
          · exact (hfτ i j).trans (by linarith)
          have hij' : i ≠ j := fun h => hirr i (h ▸ hij)
          exact mem_star4 hij' (hstar i j hij) (hin ⟨j, hij⟩) (hin ⟨i, hsymm _ _ hij⟩)
        · exact mul_nonneg hτ (ind_nonneg _)
    · positivity
  unfold dpos
  rw [hreps, ind_of_not hD, ind_of hf]
  have h1 := mul_le_mul_of_nonneg_left hP hη
  have h2 := mul_le_mul_of_nonneg_left hF hη
  nlinarith

omit hfsym in
/-- A failing root without repairs: two disjoint edges, or a triangle. -/
theorem case_norep {u v : P} (huv : E u v) (hu : ¬ cov E {u}) (hv : ¬ cov E {v}) :
    2 * (1 - 8 * τ * η) * ind (Dpos E) + 2 * η * Fpos E fw ≤ dpos E - 2 * η * Ppos E fw := by
  classical
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  have hf : ¬ cov E ∅ := fun h => by simpa using h u v huv
  have hR : ∀ i, cov E {i} ↔ i ∈ (∅ : Finset P) := by
    intro i
    simp only [Finset.notMem_empty, iff_false]
    intro h
    rcases (cov_single_iff i).1 h u v huv with h' | h'
    · exact hu (h' ▸ h)
    · exact hv (h' ▸ h)
  have hreps : reps E = 0 := by rw [reps_eq hf _ hR, Finset.card_empty]; norm_num
  -- edges avoiding `u` and `v`
  obtain ⟨a₁, b₁, h₁, ha₁, hb₁⟩ : ∃ a b, E a b ∧ a ≠ u ∧ b ≠ u := by
    rw [cov_single_iff] at hu; push Not at hu; exact hu
  obtain ⟨a₂, b₂, h₂, ha₂, hb₂⟩ : ∃ a b, E a b ∧ a ≠ v ∧ b ≠ v := by
    rw [cov_single_iff] at hv; push Not at hv; exact hv
  -- `P' ≤ 8 τ`
  have hP8 : Ppos E fw ≤ τ * 8 := by
    have := Ppos_le_card hτ hf0 hfτ hf
      ([(u, a₁), (u, b₁), (v, a₂), (v, b₂), (a₁, u), (b₁, u), (a₂, v), (b₂, v)].toFinset)
      (fun i j hij hi hj hc => ?_)
    · refine this.trans (mul_le_mul_of_nonneg_left ?_ hτ)
      have := card_list_le
        [(u, a₁), (u, b₁), (v, a₂), (v, b₂), (a₁, u), (b₁, u), (a₂, v), (b₂, v)]
      simp only [List.length] at this
      exact_mod_cast this
    · have c0 := (cov_pair_iff i j).1 hc u v huv
      have c1 := (cov_pair_iff i j).1 hc a₁ b₁ h₁
      have c2 := (cov_pair_iff i j).1 hc a₂ b₂ h₂
      exact mem_oct ha₁ hb₁ ha₂ hb₂ (swap4 c0) (swap4 c1) (swap4 c2)
  by_cases hD : Dpos E
  · -- two disjoint edges: at least four incident positions
    obtain ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl⟩ := hD
    have hF : Fpos E fw = 0 := by
      have hc := incCard_ge_four ⟨j, hij⟩ ⟨i, hsymm _ _ hij⟩ ⟨l, hkl⟩ ⟨k, hsymm _ _ hkl⟩
        (fun h => hirr i (h ▸ hij)) hik hil hjk hjl (fun h => hirr k (h ▸ hkl))
      unfold Fpos
      simp only [hc, ↓reduceIte]
    unfold dpos
    rw [hreps, ind_of ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl⟩, ind_of hf, hF]
    have := mul_le_mul_of_nonneg_left hP8 hη
    nlinarith
  · -- a triangle
    have hmeet : ∀ i j k l, E i j → E k l → i = k ∨ i = l ∨ j = k ∨ j = l := by
      intro i j k l hij hkl
      by_contra h
      push Not at h
      exact hD ⟨i, j, k, l, hij, hkl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    obtain ⟨w, hvw, hwu⟩ : ∃ w, E v w ∧ w ≠ u := by
      rcases hmeet a₁ b₁ u v h₁ huv with h | h | h | h
      · exact absurd h ha₁
      · subst h; exact ⟨b₁, h₁, hb₁⟩
      · exact absurd h hb₁
      · subst h; exact ⟨a₁, hsymm _ _ h₁, ha₁⟩
    have hwv : w ≠ v := fun h => hirr v (h ▸ hvw)
    have huw : E u w := by
      have m1 := hmeet a₂ b₂ u v h₂ huv
      have m2 := hmeet a₂ b₂ v w h₂ hvw
      rcases m1 with h | h | h | h
      · subst h
        rcases m2 with h' | h' | h' | h'
        · exact absurd h' ha₂
        · subst h'; exact absurd rfl hwu
        · exact absurd h' hb₂
        · subst h'; exact h₂
      · exact absurd h ha₂
      · subst h
        rcases m2 with h' | h' | h' | h'
        · exact absurd h' ha₂
        · subst h'; exact hsymm _ _ h₂
        · exact absurd h' hb₂
        · subst h'; exact absurd rfl hwu
      · exact absurd h hb₂
    have htri : ∀ i j, E i j → (i = u ∨ i = v ∨ i = w) := by
      intro i j hij
      by_contra h
      push Not at h
      have m1 := hmeet i j u v hij huv
      have m2 := hmeet i j v w hij hvw
      have m3 := hmeet i j u w hij huw
      rcases m1 with h1 | h1 | h1 | h1
      · exact h.1 h1
      · exact h.2.1 h1
      · subst h1
        rcases m2 with h2 | h2 | h2 | h2
        · exact h.2.1 h2
        · exact h.2.2 h2
        · exact hne h2
        · exact hwu h2.symm
      · subst h1
        rcases m3 with h3 | h3 | h3 | h3
        · exact h.1 h3
        · exact h.2.2 h3
        · exact hne h3.symm
        · exact hwv h3.symm
    have L6 : ([(u, v), (v, u), (u, w), (w, u), (v, w), (w, v)].toFinset).card ≤ 6 := by
      have := card_list_le [(u, v), (v, u), (u, w), (w, u), (v, w), (w, v)]
      simpa using this
    -- `P' ≤ 6 τ`
    have hP6 : Ppos E fw ≤ τ * 6 := by
      have := Ppos_le_card hτ hf0 hfτ hf
        ([(u, v), (v, u), (u, w), (w, u), (v, w), (w, v)].toFinset)
        (fun i j hij hi hj hc => ?_)
      · exact this.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast L6) hτ)
      · have c1 := swap4 ((cov_pair_iff i j).1 hc u v huv)
        have c2 := swap4 ((cov_pair_iff i j).1 hc v w hvw)
        have c3 := swap4 ((cov_pair_iff i j).1 hc u w huw)
        exact mem_tri hij (tri_left hne hwu.symm hwv.symm c1 c2 c3)
          (tri_left hne hwu.symm hwv.symm (swapij c1) (swapij c2) (swapij c3))
    -- `F' ≤ 6 τ`
    have hF6 : Fpos E fw ≤ τ * 6 := by
      refine (Fpos_le hf0).trans ?_
      unfold Fall
      refine (sum_le_card ([(u, v), (v, u), (u, w), (w, u), (v, w), (w, v)].toFinset)
        fun i j => ?_).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast L6) hτ)
      split_ifs with hij
      · rw [ind_of]
        · linarith [hfτ i j]
        have hij' : i ≠ j := fun h => hirr i (h ▸ hij)
        exact mem_tri hij' (htri i j hij) (htri j i (hsymm _ _ hij))
      · exact mul_nonneg hτ (ind_nonneg _)
    unfold dpos
    rw [hreps, ind_of_not hD, ind_of hf]
    have h1 := mul_le_mul_of_nonneg_left hP6 hη
    have h2 := mul_le_mul_of_nonneg_left hF6 hη
    nlinarith

/-- **The pointwise inequality (6.4)**: `d' - 2 η P' ≥ 2 (1 - 8 τ η) 1_D + 2 η F'`. -/
theorem pointwise_graph :
    2 * (1 - 8 * τ * η) * ind (Dpos E) + 2 * η * Fpos E fw ≤ dpos E - 2 * η * Ppos E fw := by
  by_cases hc : cov E ∅
  · exact case_empty hf0 hc
  · obtain ⟨u, v, huv⟩ : ∃ u v, E u v := by
      unfold cov at hc; push Not at hc
      obtain ⟨u, v, h, -⟩ := hc
      exact ⟨u, v, h⟩
    by_cases hu : cov E {u} <;> by_cases hv : cov E {v}
    · exact case_edge hsymm hirr hf0 hfsym hη huv hu hv
    · exact case_star hsymm hirr hf0 hτ hfτ hη hτη huv hu hv
    · have := case_star hsymm hirr hf0 hτ hfτ hη hτη (hsymm _ _ huv) hv hu
      exact this
    · exact case_norep hsymm hirr hf0 hτ hfτ hη hτη huv hu hv

end cases

end

end S6

end Papers.turan_poisson_insertion
