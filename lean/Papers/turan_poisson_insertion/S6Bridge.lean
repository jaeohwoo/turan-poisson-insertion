/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S6Comb
public import Papers.turan_poisson_insertion.S6Graph

/-!
# Section 6: the pointwise inequality (6.4) for count vectors

A feasible list `n` and a root `r` give the quantities of the proof of Corollary 6.2 in count
form (`S = lists 2 W`, `U_r(m) = 1(m + e_r ∈ S)`):

* `dcnt = 2 · 1_fail - #repairs`;
* `Pcnt = ∑_{a,b} (n)_{e_a+e_b} f(a,b) [U_r(n) - U_r(n-a) - U_r(n-b) + U_r(n-a-b)]`, the signed
  sum over ordered pairs of positions of `f` times the backward second difference;
* `incCnt = ∑_a n_a 1(a lies in a link edge)`, the number of positions incident to link edges;
* `Fcnt`: the sum of `f` over ordered link edges if `incCnt ≤ 3`, and `0` otherwise.

Enumerating the positions of `n` (any `y : ι → X` with `cntI y = n`) turns these into the graph
quantities of `S6Graph` (`dpos_eq`, `Ppos_eq`, `Fpos_eq`, `Dpos_of_two`), and
`pointwise_count` is (6.4) for count vectors.
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop}

/-! ### Count-form quantities -/

section defs

variable (W) (f : X → X → ℝ)

/-- `U_r(m) = 1(m + e_r ∈ S)`. -/
@[expose] noncomputable def Ur (r : X) (m : X → ℕ) : ℝ := if m + unit r ∈ lists 2 W then 1 else 0

/-- `d' = 2 · 1_fail - #repairs`. -/
@[expose] noncomputable def dcnt (n : X → ℕ) (r : X) : ℝ :=
  2 * (if n + unit r ∉ lists 2 W then 1 else 0)
    - ∑ i, (n i : ℝ) * (if n + unit r ∉ lists 2 W ∧ n - unit i + unit r ∈ lists 2 W then 1 else 0)

/-- `P'`, in count form. -/
@[expose] noncomputable def Pcnt (n : X → ℕ) (r : X) : ℝ :=
  ∑ a, ∑ b, (descProd n (unit a + unit b) : ℝ) * (f a b * (Ur W r n - Ur W r (n - unit a)
    - Ur W r (n - unit b) + Ur W r (n - unit a - unit b)))

open Classical in
/-- The number of positions incident to link edges of `r`. -/
@[expose] noncomputable def incCnt (n : X → ℕ) (r : X) : ℕ :=
  ∑ a, n a * (if ∃ b, unit a + unit b ≤ n ∧ W (tri a b r) then 1 else 0)

open Classical in
/-- `F'`, in count form. -/
@[expose] noncomputable def Fcnt (n : X → ℕ) (r : X) : ℝ :=
  if incCnt W n r ≤ 3 then
    ∑ a, ∑ b, (descProd n (unit a + unit b) : ℝ) * (f a b * Wt W a b r)
  else 0

end defs

/-! ### Enumerating positions -/

section positions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → X)

omit [DecidableEq ι] in
theorem sum_pos_eq {M : Type*} [AddCommMonoid M] (g : X → M) :
    ∑ p, g (y p) = ∑ a, cntI y a • g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const]
  congr 1
  unfold cntI
  rw [Finset.card_filter]

omit [DecidableEq ι] in
theorem sum_pos_eq_real (g : X → ℝ) : ∑ p, g (y p) = ∑ a, (cntI y a : ℝ) * g a := by
  rw [sum_pos_eq]; simp [nsmul_eq_mul]

/-- `∑_{a,b} (n)_{e_a+e_b} G(a,b) = ∑_{i ≠ j} G(y_i, y_j)`. -/
theorem sum_pairs_eq (G : X → X → ℝ) :
    ∑ a, ∑ b, (descProd (cntI y) (unit a + unit b) : ℝ) * G a b
      = ∑ i, ∑ j, if i ≠ j then G (y i) (y j) else 0 := by
  have e1 : ∀ i, (∑ j, if i ≠ j then G (y i) (y j) else 0)
      = ∑ j, G (y i) (y j) - G (y i) (y i) := by
    intro i
    have : ∀ j, (if i ≠ j then G (y i) (y j) else 0)
        = G (y i) (y j) - if i = j then G (y i) (y j) else 0 := by
      intro j; by_cases h : i = j <;> simp [h]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  simp_rw [e1]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, G (y i) (y j) = ∑ a, (cntI y a : ℝ) * ∑ b, (cntI y b : ℝ) * G a b :=
    (Finset.sum_congr rfl fun i _ => sum_pos_eq_real y (G (y i))).trans
      (sum_pos_eq_real y (fun a => ∑ b, (cntI y b : ℝ) * G a b))
  rw [h1, sum_pos_eq_real y (fun a => G a a)]
  simp_rw [descProd_unit2_real, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [ite_mul]

omit [Fintype ι] [Fintype X] [DecidableEq ι] in
theorem cntS_single (i : ι) : cntS y {i} = unit (y i) := by
  classical
  change cntS y (insert i ∅) = _
  rw [cntS_insert y (Finset.notMem_empty i), cntS_empty, zero_add]

omit [Fintype ι] [Fintype X] in
theorem cntS_pair {i j : ι} (hij : i ≠ j) : cntS y {i, j} = unit (y i) + unit (y j) := by
  rw [cntS_insert y (by simp [hij]), cntS_single, add_comm]

omit [Fintype X] in
theorem cntS_compl (T : Finset ι) : cntS y Tᶜ = cntI y - cntS y T := by
  have := cntS_add_compl y T
  funext a
  have := congrFun this a
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  omega

/-- The link relation on positions: `E i j` iff `i ≠ j` and `W(y_i, y_j, r) = 1`. -/
@[expose] def Elink (W : (X → ℕ) → Prop) (r : X) (i j : ι) : Prop := i ≠ j ∧ W (tri (y i) (y j) r)

omit [Fintype ι] [Fintype X] [DecidableEq ι] in
theorem Elink_symm {r : X} {i j : ι} (h : Elink y W r i j) : Elink y W r j i :=
  ⟨Ne.symm h.1, by rw [tri_swap12]; exact h.2⟩

omit [Fintype ι] [Fintype X] [DecidableEq ι] in
theorem Elink_irr {r : X} (i : ι) : ¬ Elink y W r i i := fun h => h.1 rfl

variable (hdiag : ∀ i, W (Pi.single i (2 + 1)))
include hdiag

/-- Deleting a set `T` of positions makes the root insertable iff `T` covers the link. -/
theorem cov_iff (hn : cntI y ∈ lists 2 W) (r : X) (T : Finset ι) :
    cov (Elink y W r) T ↔ cntS y Tᶜ + unit r ∈ lists 2 W := by
  have hm : cntS y Tᶜ ∈ lists 2 W :=
    lists_down_add hdiag _ (cntS y T) (by rw [add_comm, cntS_add_compl]; exact hn)
  constructor
  · intro hc
    by_contra h
    obtain ⟨e₁, e₂, hle, hW⟩ := core hdiag hm h
    obtain ⟨S, hST, hS⟩ := exists_cntS_eq y Tᶜ _ hle
    have hcard : S.card = 2 := by rw [← len_cntS y S, hS, len_unit2]
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hcard
    rw [cntS_pair y hij] at hS
    have hW' : W (tri (y i) (y j) r) := by unfold tri; rw [hS]; exact hW
    have hi : i ∈ Tᶜ := hST (by simp)
    have hj : j ∈ Tᶜ := hST (by simp)
    rw [Finset.mem_compl] at hi hj
    rcases hc i j ⟨hij, hW'⟩ with h' | h'
    · exact hi h'
    · exact hj h'
  · intro hmem i j hE
    by_contra hc
    push Not at hc
    have hsub : ({i, j} : Finset ι) ⊆ Tᶜ := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_compl]
      rcases hk with rfl | rfl
      exacts [hc.1, hc.2]
    have hle := cntS_mono y hsub
    rw [cntS_pair y hE.1] at hle
    exact not_mem_of_edge hle (len_unit2 _ _) hE.2 hmem

omit hdiag in
theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases h : p
  · rw [ind_of h]; simp [h]
  · rw [ind_of_not h]; simp [h]

theorem ind_cov (hn : cntI y ∈ lists 2 W) (r : X) (T : Finset ι) :
    ind (cov (Elink y W r) T) = Ur W r (cntS y Tᶜ) := by
  rw [ind_congr (cov_iff y hdiag hn r T), ind_eq_ite]; rfl

omit [DecidableEq ι] in
/-- `d'` on positions equals `d'` in count form. -/
theorem dpos_eq (hn : cntI y ∈ lists 2 W) (r : X) :
    dpos (Elink y W r) = dcnt W (cntI y) r := by
  classical
  have h0 : cov (Elink y W r) ∅ ↔ cntI y + unit r ∈ lists 2 W := by
    rw [cov_iff y hdiag hn r, Finset.compl_empty, cntS_univ]
  have h1 : ∀ p : ι, cov (Elink y W r) {p} ↔ cntI y - unit (y p) + unit r ∈ lists 2 W := by
    intro p; rw [cov_iff y hdiag hn r, cntS_compl, cntS_single]
  unfold dpos reps dcnt
  congr 1
  · congr 1
    rw [ind_congr (not_congr h0), ind_eq_ite]
  · have : ∀ p : ι, ind (¬ cov (Elink y W r) ∅ ∧ cov (Elink y W r) {p})
        = (fun a => if cntI y + unit r ∉ lists 2 W ∧ cntI y - unit a + unit r ∈ lists 2 W
            then (1 : ℝ) else 0) (y p) := by
      intro p
      rw [ind_congr (and_congr (not_congr h0) (h1 p)), ind_eq_ite]
    simp_rw [this]
    exact sum_pos_eq_real y (fun a => if cntI y + unit r ∉ lists 2 W ∧
      cntI y - unit a + unit r ∈ lists 2 W then (1 : ℝ) else 0)

/-- `P'` on positions equals `P'` in count form. -/
theorem Ppos_eq (hn : cntI y ∈ lists 2 W) (r : X) (f : X → X → ℝ) :
    Ppos (Elink y W r) (fun i j => f (y i) (y j)) = Pcnt W f (cntI y) r := by
  unfold Ppos Pcnt
  rw [sum_pairs_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · congr 1
    unfold bpair
    rw [ind_cov y hdiag hn, ind_cov y hdiag hn, ind_cov y hdiag hn, ind_cov y hdiag hn,
      Finset.compl_empty, cntS_univ, cntS_compl, cntS_compl, cntS_compl, cntS_single,
      cntS_single, cntS_pair y hij]
    congr 2
    funext a
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  · rfl

omit hdiag [DecidableEq ι] in
/-- `F'` on positions equals `F'` in count form. -/
theorem Fpos_eq (r : X) (f : X → X → ℝ) :
    Fpos (Elink y W r) (fun i j => f (y i) (y j)) = Fcnt W f (cntI y) r := by
  classical
  have hF : Fall (Elink y W r) (fun i j => f (y i) (y j))
      = ∑ a, ∑ b, (descProd (cntI y) (unit a + unit b) : ℝ) * (f a b * Wt W a b r) := by
    rw [sum_pairs_eq]
    unfold Fall
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [Elink_irr y]
    · by_cases hW : W (tri (y i) (y j) r)
      · have : Elink y W r i j := ⟨hij, hW⟩
        simp [hij, this, Wt_eq_one hW]
      · have : ¬ Elink y W r i j := fun h => hW h.2
        have hWt : Wt W (y i) (y j) r = 0 := by unfold Wt Wi; simp [hW]
        simp [this, hij, hWt]
  have hI : incCard (Elink y W r) = incCnt W (cntI y) r := by
    unfold incCard incCnt
    rw [Finset.card_filter]
    have key : ∀ p : ι, (∃ j, Elink y W r p j)
        ↔ ∃ b, unit (y p) + unit b ≤ cntI y ∧ W (tri (y p) b r) := by
      intro p
      constructor
      · rintro ⟨j, hpj, hW⟩
        refine ⟨y j, ?_, hW⟩
        rw [← cntS_pair y hpj, ← cntS_univ]
        exact cntS_mono y (Finset.subset_univ _)
      · rintro ⟨b, hle, hW⟩
        have hb : 0 < cntS y {p}ᶜ b := by
          rw [cntS_compl, cntS_single]
          have := hle b
          simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
          have hu : unit b b = 1 := by simp [unit]
          omega
        unfold cntS at hb
        obtain ⟨j, hj, hjb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb.ne'
        have hjb' : y j = b := by by_contra h; simp [h] at hjb
        refine ⟨j, fun h => ?_, by rw [hjb']; exact hW⟩
        rw [Finset.mem_compl, Finset.mem_singleton] at hj
        exact hj h.symm
    simp_rw [key]
    refine (sum_pos_eq y (fun a => if ∃ b, unit a + unit b ≤ cntI y ∧ W (tri a b r)
      then (1 : ℕ) else 0)).trans ?_
    simp [smul_eq_mul]
  unfold Fpos Fcnt
  rw [hI, hF]

omit hdiag [DecidableEq ι] in
/-- Two disjoint link edges in count form give two disjoint link edges on positions. -/
theorem Dpos_of_two (r : X) (h : TwoDisjoint 2 W (cntI y) r) : Dpos (Elink y W r) := by
  classical
  obtain ⟨b₁, b₂, hsub, ⟨hb₁, hl₁, hW₁⟩, ⟨hb₂, hl₂, hW₂⟩⟩ := h
  obtain ⟨S, -, hS⟩ := exists_cntS_eq y univ (b₁ + b₂) (by rw [cntS_univ]; exact hsub)
  obtain ⟨S₁, hS₁, hS₁e⟩ := exists_cntS_eq y S b₁ (by rw [hS]; intro a; simp)
  have hS₂e : cntS y (S \ S₁) = b₂ := by
    have := cntS_sdiff_add y hS₁
    rw [hS, hS₁e] at this
    funext a; have := congrFun this a; simp only [Pi.add_apply] at this; omega
  have hc₁ : S₁.card = 2 := by rw [← len_cntS y S₁, hS₁e, hl₁]
  have hc₂ : (S \ S₁).card = 2 := by rw [← len_cntS y _, hS₂e, hl₂]
  obtain ⟨i, j, hij, hS₁'⟩ := Finset.card_eq_two.1 hc₁
  obtain ⟨k, l, hkl, hS₂'⟩ := Finset.card_eq_two.1 hc₂
  have hdisj : Disjoint S₁ (S \ S₁) := Finset.disjoint_sdiff
  rw [hS₂', hS₁'] at hdisj
  rw [hS₁', cntS_pair y hij] at hS₁e
  rw [hS₂', cntS_pair y hkl] at hS₂e
  refine ⟨i, j, k, l, ⟨hij, ?_⟩, ⟨hkl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold tri; rw [hS₁e]; exact hW₁
  · unfold tri; rw [hS₂e]; exact hW₂
  · exact fun h => Finset.disjoint_left.1 hdisj (by simp : i ∈ ({i, j} : Finset ι)) (by simp [h])
  · exact fun h => Finset.disjoint_left.1 hdisj (by simp : i ∈ ({i, j} : Finset ι)) (by simp [h])
  · exact fun h => Finset.disjoint_left.1 hdisj (by simp : j ∈ ({i, j} : Finset ι)) (by simp [h])
  · exact fun h => Finset.disjoint_left.1 hdisj (by simp : j ∈ ({i, j} : Finset ι)) (by simp [h])

end positions

/-! ### The pointwise inequality (6.4) -/

/-- **(6.4) for count vectors**: for a feasible `n`, a root `r`, `0 ≤ f ≤ τ` symmetric,
`η ≥ 0` and `12 τ η ≤ 1`,
`d' - 2 η P' ≥ 2 (1 - 8 τ η) 1{two disjoint link edges} + 2 η F'`. -/
theorem pointwise_count (hdiag : ∀ i, W (Pi.single i (2 + 1))) {f : X → X → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b) (hfsym : ∀ a b, f a b = f b a) {τ η : ℝ} (hτ : 0 ≤ τ)
    (hfτ : ∀ a b, f a b ≤ τ) (hη : 0 ≤ η) (hτη : 12 * τ * η ≤ 1) {n : X → ℕ}
    (hn : n ∈ lists 2 W) (r : X) :
    2 * (1 - 8 * τ * η) * ind (TwoDisjoint 2 W n r) + 2 * η * Fcnt W f n r
      ≤ dcnt W n r - 2 * η * Pcnt W f n r := by
  obtain ⟨y, hy⟩ := exists_cnt_eq n (k := len n) rfl
  rw [cnt_eq_cntI] at hy
  rw [← hy] at hn ⊢
  have h := pointwise_graph (E := Elink y W r) (fw := fun i j => f (y i) (y j))
    (fun i j => Elink_symm y) (Elink_irr y) (fun i j => hf0 _ _) (fun i j => hfsym _ _) hτ
    (fun i j => hfτ _ _) hη hτη
  rw [dpos_eq y hdiag hn, Ppos_eq y hdiag hn, Fpos_eq y] at h
  have hD : ind (TwoDisjoint 2 W (cntI y) r) ≤ ind (Dpos (Elink y W r)) := by
    by_cases hT : TwoDisjoint 2 W (cntI y) r
    · rw [ind_of hT, ind_of (Dpos_of_two y r hT)]
    · rw [ind_of_not hT]; exact ind_nonneg _
  have hc : 0 ≤ 2 * (1 - 8 * τ * η) := by nlinarith [mul_nonneg hτ hη]
  nlinarith [mul_le_mul_of_nonneg_left hD hc]

end

end S6

end Papers.turan_poisson_insertion
