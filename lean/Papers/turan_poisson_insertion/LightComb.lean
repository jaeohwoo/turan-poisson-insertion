/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Assembly

/-!
# Lemma 4.2, combinatorial part: marked positions and the event `E`

In the proof of Lemma 4.2 there are `2ℓ + 1` marked positions: a root `v` and two groups
`a, b` of `ℓ` labels. We index them by `Mk ℓ = Option (Fin ℓ ⊕ Fin ℓ)` (`none` is the root),
and `mk v a b : Mk ℓ → X` gives their labels. The prescribed edges are the sets `Pa`
(root and group `a`) and `Pb`.

`Good m v a b` is the event `E` of the paper for the list `m`: no set `S` of marked positions
other than the prescribed edges is completed to a forbidden edge by positions of `m`.

* `good_feasible`: on `E` the enlarged list `m + a + b` is feasible;
* `one_le_bad`: if `E` fails for a feasible `m`, the union bound `Bad` is at least `1`;
* `sum_pairs_le`: on `E`, the ordered pairs of disjoint link edges are counted exactly
  `2 (ℓ!)²` times: `∑_{a,b} 1[⋯ E(n - a - b)] (n)_{a+b} ≤ 2 (ℓ!)² 1[two disjoint link edges]`.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ}

/-- The marked positions: the root and two groups of `ℓ`. -/
abbrev Mk (ℓ : ℕ) := Option (Fin ℓ ⊕ Fin ℓ)

/-- The labels of the marked positions. -/
@[expose] def mk (v : X) (a b : Fin ℓ → X) : Mk ℓ → X
  | none => v
  | some (Sum.inl k) => a k
  | some (Sum.inr k) => b k

/-- Positions of group `a` in `S`. -/
@[expose] def grpA (S : Finset (Mk ℓ)) : Finset (Fin ℓ) := univ.filter fun k => some (Sum.inl k) ∈ S

/-- Positions of group `b` in `S`. -/
@[expose] def grpB (S : Finset (Mk ℓ)) : Finset (Fin ℓ) := univ.filter fun k => some (Sum.inr k) ∈ S

/-- Membership in the prescribed edge `{v} ∪ a`. -/
@[expose] def isA : Mk ℓ → Bool
  | none => true
  | some (Sum.inl _) => true
  | some (Sum.inr _) => false

/-- Membership in the prescribed edge `{v} ∪ b`. -/
@[expose] def isB : Mk ℓ → Bool
  | none => true
  | some (Sum.inl _) => false
  | some (Sum.inr _) => true

@[simp] theorem isA_none : isA (none : Mk ℓ) = true := rfl
@[simp] theorem isA_inl (k : Fin ℓ) : isA (some (Sum.inl k) : Mk ℓ) = true := rfl
@[simp] theorem isA_inr (k : Fin ℓ) : isA (some (Sum.inr k) : Mk ℓ) = false := rfl
@[simp] theorem isB_none : isB (none : Mk ℓ) = true := rfl
@[simp] theorem isB_inl (k : Fin ℓ) : isB (some (Sum.inl k) : Mk ℓ) = false := rfl
@[simp] theorem isB_inr (k : Fin ℓ) : isB (some (Sum.inr k) : Mk ℓ) = true := rfl

/-- The prescribed edge `{v} ∪ a`. -/
@[expose] def Pa (ℓ : ℕ) : Finset (Mk ℓ) := univ.filter fun o => isA o = true

/-- The prescribed edge `{v} ∪ b`. -/
@[expose] def Pb (ℓ : ℕ) : Finset (Mk ℓ) := univ.filter fun o => isB o = true

omit [DecidableEq X] in
theorem sum_mk {M : Type*} [AddCommMonoid M] (S : Finset (Mk ℓ)) (f : Mk ℓ → M) :
    ∑ o ∈ S, f o = (if none ∈ S then f none else 0) + ∑ k ∈ grpA S, f (some (Sum.inl k))
      + ∑ k ∈ grpB S, f (some (Sum.inr k)) := by
  have h1 : ∑ o ∈ S, f o = ∑ o, if o ∈ S then f o else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext o; simp
  rw [h1, Fintype.sum_option, Fintype.sum_sum_type]
  unfold grpA grpB
  rw [Finset.sum_filter, Finset.sum_filter, add_assoc]

omit [Fintype X] in
theorem cntS_mk (v : X) (a b : Fin ℓ → X) (S : Finset (Mk ℓ)) :
    cntS (mk v a b) S = (if none ∈ S then unit v else 0) + cntS a (grpA S) + cntS b (grpB S) := by
  funext i
  simp only [cntS, Pi.add_apply]
  rw [sum_mk S]
  have hn : (if none ∈ S then (if mk v a b none = i then 1 else 0) else 0)
      = (if none ∈ S then unit v else 0) i := by
    split_ifs <;> simp_all [mk, unit, eq_comm]
  rw [hn]
  rfl

theorem card_mk (S : Finset (Mk ℓ)) :
    S.card = (if none ∈ S then 1 else 0) + (grpA S).card + (grpB S).card := by
  rw [Finset.card_eq_sum_ones, sum_mk S, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]

theorem none_mem_Pa : (none : Mk ℓ) ∈ Pa ℓ := by simp [Pa]
theorem none_mem_Pb : (none : Mk ℓ) ∈ Pb ℓ := by simp [Pb]
theorem grpA_Pa : grpA (Pa ℓ) = univ := by ext k; simp [grpA, Pa]
theorem grpB_Pa : grpB (Pa ℓ) = ∅ := by ext k; simp [grpB, Pa]
theorem grpA_Pb : grpA (Pb ℓ) = ∅ := by ext k; simp [grpA, Pb]
theorem grpB_Pb : grpB (Pb ℓ) = univ := by ext k; simp [grpB, Pb]

theorem card_Pa : (Pa ℓ).card = ℓ + 1 := by
  rw [card_mk, grpA_Pa, grpB_Pa]; simp [none_mem_Pa, add_comm]

theorem card_Pb : (Pb ℓ).card = ℓ + 1 := by
  rw [card_mk, grpA_Pb, grpB_Pb]; simp [none_mem_Pb, add_comm]

omit [Fintype X] in
theorem cntS_Pa (v : X) (a b : Fin ℓ → X) : cntS (mk v a b) (Pa ℓ) = unit v + cnt a := by
  rw [cntS_mk, grpA_Pa, grpB_Pa, cntS_empty, cntS_univ, cnt_eq_cntI]
  simp [none_mem_Pa]

omit [Fintype X] in
theorem cntS_Pb (v : X) (a b : Fin ℓ → X) : cntS (mk v a b) (Pb ℓ) = unit v + cnt b := by
  rw [cntS_mk, grpA_Pb, grpB_Pb, cntS_empty, cntS_univ, cnt_eq_cntI]
  simp [none_mem_Pb]

omit [Fintype X] in
theorem cntS_univ_mk (v : X) (a b : Fin ℓ → X) :
    cntS (mk v a b) univ = unit v + (cnt a + cnt b) := by
  have hA : grpA (univ : Finset (Mk ℓ)) = univ := by ext; simp [grpA]
  have hB : grpB (univ : Finset (Mk ℓ)) = univ := by ext; simp [grpB]
  rw [cntS_mk, hA, hB, cntS_univ, cntS_univ, cnt_eq_cntI, cnt_eq_cntI]
  simp [add_assoc]

omit [Fintype X] in
theorem cntS_erase_none_mk (v : X) (a b : Fin ℓ → X) :
    cntS (mk v a b) (univ.erase none) = cnt a + cnt b := by
  have hA : grpA ((univ : Finset (Mk ℓ)).erase none) = univ := by ext; simp [grpA]
  have hB : grpB ((univ : Finset (Mk ℓ)).erase none) = univ := by ext; simp [grpB]
  rw [cntS_mk, hA, hB, cntS_univ, cntS_univ, cnt_eq_cntI, cnt_eq_cntI]
  simp

/-! ### The event `E` -/

variable (ℓ) (W : (X → ℕ) → Prop)

/-- The event `E` for the list `m`: apart from the prescribed edges, no set `S` of marked
positions is completed to a forbidden edge by positions `d ≤ m`. -/
@[expose] def Good (m : X → ℕ) (v : X) (a b : Fin ℓ → X) : Prop :=
  ∀ S : Finset (Mk ℓ), S ≠ Pa ℓ → S ≠ Pb ℓ → ∀ d, d ≤ m →
    len (cntS (mk v a b) S) + len d = ℓ + 1 → ¬ W (cntS (mk v a b) S + d)

variable {ℓ W}

/-- On `E`, the enlarged list `m + a + b` is feasible. -/
theorem good_feasible (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) {m : X → ℕ} {v : X}
    {a b : Fin ℓ → X} (hG : Good ℓ W m v a b) : m + (cnt a + cnt b) ∈ lists ℓ W := by
  rw [mem_lists hdiag]
  intro e he hlen hW
  obtain ⟨e₁, d, he₁, hd, rfl⟩ := exists_split_le he
  rw [← cntS_erase_none_mk v a b] at he₁
  obtain ⟨S, hS, hSe⟩ := exists_cntS_eq (mk v a b) _ e₁ he₁
  have hnone : (none : Mk ℓ) ∉ S := fun h => by simpa using hS h
  refine hG S (fun h => hnone (h ▸ none_mem_Pa)) (fun h => hnone (h ▸ none_mem_Pb)) d hd ?_ ?_
  · rw [hSe, ← len_add]; exact hlen
  · rw [hSe]; exact hW

/-- `Comp(m, σ)`: `(r - |σ|)!` times the number of completions of `σ` to a forbidden edge by
positions of `m`. -/
@[expose] noncomputable def Comp (ℓ : ℕ) (W : (X → ℕ) → Prop) (m σ : X → ℕ) : ℝ :=
  if len σ ≤ ℓ + 1 then
    ∑ c : Fin (ℓ + 1 - len σ) → X, (descProd m (cnt c) : ℝ) * Wi W (σ + cnt c) else 0

theorem Comp_nonneg (m σ : X → ℕ) : 0 ≤ Comp ℓ W m σ := by
  unfold Comp
  split_ifs
  · exact Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (Wi_nonneg _)
  · exact le_rfl

open Classical in
/-- The sets of marked positions entering the union bound. -/
@[expose] noncomputable def Tset (ℓ : ℕ) : Finset (Finset (Mk ℓ)) :=
  univ.filter fun S => S ≠ Pa ℓ ∧ S ≠ Pb ℓ ∧ S ≠ ∅

/-- The union bound for the failure of `E`. -/
@[expose] noncomputable def Bad (ℓ : ℕ) (W : (X → ℕ) → Prop) (m : X → ℕ) (v : X)
    (a b : Fin ℓ → X) : ℝ :=
  ∑ S ∈ Tset ℓ, Comp ℓ W m (cntS (mk v a b) S) / (ℓ + 1 - S.card).factorial

theorem Bad_nonneg (m : X → ℕ) (v : X) (a b : Fin ℓ → X) : 0 ≤ Bad ℓ W m v a b :=
  Finset.sum_nonneg fun S _ => div_nonneg (Comp_nonneg _ _) (by positivity)

/-- If `E` fails for a feasible list, the union bound is at least one. -/
theorem one_le_bad (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) {m : X → ℕ} (hm : m ∈ lists ℓ W)
    {v : X} {a b : Fin ℓ → X} (hG : ¬ Good ℓ W m v a b) : 1 ≤ Bad ℓ W m v a b := by
  classical
  unfold Good at hG
  push Not at hG
  obtain ⟨S, hSa, hSb, d, hd, hlen, hW⟩ := hG
  have hS0 : S ≠ ∅ := by
    rintro rfl
    rw [mem_lists hdiag] at hm
    simp only [cntS_empty, zero_add] at hW hlen
    have h0 : len (0 : X → ℕ) = 0 := (len_eq_zero_iff 0).2 rfl
    exact hm d hd (by omega) hW
  have hmem : S ∈ Tset ℓ := by simp [Tset, hSa, hSb, hS0]
  have hlen' : len (cntS (mk v a b) S) ≤ ℓ + 1 := by omega
  have hdlen : len d = ℓ + 1 - S.card := by rw [len_cntS] at hlen; omega
  have hterm : 1 ≤ Comp ℓ W m (cntS (mk v a b) S) / (ℓ + 1 - S.card).factorial := by
    rw [le_div_iff₀ (by positivity), one_mul]
    unfold Comp
    simp only [hlen', ↓reduceIte]
    rw [len_cntS]
    exact factorial_le_sum_descProd hd hdlen (fun c => Wi W (cntS (mk v a b) S + c))
      (fun c => Wi_nonneg _) (by simp [Wi, hW])
  calc (1 : ℝ) ≤ Comp ℓ W m (cntS (mk v a b) S) / (ℓ + 1 - S.card).factorial := hterm
    _ ≤ Bad ℓ W m v a b :=
      Finset.single_le_sum (f := fun S => Comp ℓ W m (cntS (mk v a b) S)
        / (ℓ + 1 - S.card).factorial)
        (fun S _ => div_nonneg (Comp_nonneg _ _) (by positivity)) hmem

/-! ### Consequences of `E` for the counting of link edges -/

variable {m : X → ℕ} {v : X} {a b : Fin ℓ → X}

omit [Fintype X] in
theorem exists_label {k : ℕ} {a : Fin k → X} {i : X} (h : 0 < cnt a i) : ∃ j, a j = i := by
  unfold cnt at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨j, by by_contra hne; simp [hne] at hj⟩

theorem ne_Pa_of_card {S : Finset (Mk ℓ)} (h : S.card ≠ ℓ + 1) : S ≠ Pa ℓ :=
  fun e => h (e ▸ card_Pa)

theorem ne_Pb_of_card {S : Finset (Mk ℓ)} (h : S.card ≠ ℓ + 1) : S ≠ Pb ℓ :=
  fun e => h (e ▸ card_Pb)

/-- On `E`, every link edge of the root in `m + a + b` is `a` or `b`. -/
theorem good_link (hG : Good ℓ W m v a b) {d : X → ℕ} (hd : d ≤ m + (cnt a + cnt b))
    (hlen : len d = ℓ) (hW : W (d + unit v)) : d = cnt a ∨ d = cnt b := by
  have he : d + unit v ≤ m + cntS (mk v a b) univ := by
    rw [cntS_univ_mk]
    intro i; have := hd i; simp only [Pi.add_apply] at this ⊢; omega
  obtain ⟨e₁, d', he₁, hd', heq⟩ := exists_split_le he
  obtain ⟨S, -, hSe⟩ := exists_cntS_eq (mk v a b) _ e₁ he₁
  have hlen2 : len e₁ + len d' = ℓ + 1 := by
    rw [← len_add, ← heq, len_add, hlen, len_unit]
  by_cases hSa : S = Pa ℓ
  · have h1 : len e₁ = ℓ + 1 := by rw [← hSe, len_cntS, hSa, card_Pa]
    have hd0 : d' = 0 := (len_eq_zero_iff d').1 (by omega)
    left
    rw [hd0, add_zero, ← hSe, hSa, cntS_Pa, add_comm] at heq
    exact add_left_cancel heq
  by_cases hSb : S = Pb ℓ
  · have h1 : len e₁ = ℓ + 1 := by rw [← hSe, len_cntS, hSb, card_Pb]
    have hd0 : d' = 0 := (len_eq_zero_iff d').1 (by omega)
    right
    rw [hd0, add_zero, ← hSe, hSb, cntS_Pb, add_comm] at heq
    exact add_left_cancel heq
  exfalso
  refine hG S hSa hSb d' hd' (by rw [hSe]; exact hlen2) ?_
  rw [hSe, ← heq]; exact hW

theorem card_Pa_erase (k : Fin ℓ) : ((Pa ℓ).erase (some (Sum.inl k))).card = ℓ := by
  rw [Finset.card_erase_of_mem (by simp [Pa]), card_Pa]; rfl

theorem card_Pb_erase (k : Fin ℓ) : ((Pb ℓ).erase (some (Sum.inr k))).card = ℓ := by
  rw [Finset.card_erase_of_mem (by simp [Pb]), card_Pb]; rfl

omit [Fintype X] in
theorem cntS_Pa_erase (v : X) (a b : Fin ℓ → X) (k : Fin ℓ) :
    cntS (mk v a b) ((Pa ℓ).erase (some (Sum.inl k))) + unit (a k) = unit v + cnt a := by
  have hk : some (Sum.inl k) ∉ (Pa ℓ).erase (some (Sum.inl k)) := by simp
  have := cntS_insert (mk v a b) hk
  rw [Finset.insert_erase (by simp [Pa]), cntS_Pa] at this
  rw [this]; rfl

omit [Fintype X] in
theorem cntS_Pb_erase (v : X) (a b : Fin ℓ → X) (k : Fin ℓ) :
    cntS (mk v a b) ((Pb ℓ).erase (some (Sum.inr k))) + unit (b k) = unit v + cnt b := by
  have hk : some (Sum.inr k) ∉ (Pb ℓ).erase (some (Sum.inr k)) := by simp
  have := cntS_insert (mk v a b) hk
  rw [Finset.insert_erase (by simp [Pb]), cntS_Pb] at this
  rw [this]; rfl

/-- On `E`, the list `m` has no label of the edge `a`. -/
theorem good_sat_a (hG : Good ℓ W m v a b) (hW : W (cnt a + unit v)) {i : X}
    (hi : 0 < cnt a i) : m i = 0 := by
  by_contra hm
  obtain ⟨k, hk⟩ := exists_label hi
  set S := (Pa ℓ).erase (some (Sum.inl k))
  have hcard : S.card = ℓ := card_Pa_erase k
  refine hG S (ne_Pa_of_card (by omega)) (ne_Pb_of_card (by omega)) (unit i) ?_ ?_ ?_
  · intro j; by_cases hj : j = i
    · subst hj; simp [unit]; omega
    · simp [unit, hj]
  · rw [len_cntS, hcard, len_unit]
  · rw [← hk, cntS_Pa_erase, add_comm]; exact hW

/-- On `E`, the list `m` has no label of the edge `b`. -/
theorem good_sat_b (hG : Good ℓ W m v a b) (hW : W (cnt b + unit v)) {i : X}
    (hi : 0 < cnt b i) : m i = 0 := by
  by_contra hm
  obtain ⟨k, hk⟩ := exists_label hi
  set S := (Pb ℓ).erase (some (Sum.inr k))
  have hcard : S.card = ℓ := card_Pb_erase k
  refine hG S (ne_Pa_of_card (by omega)) (ne_Pb_of_card (by omega)) (unit i) ?_ ?_ ?_
  · intro j; by_cases hj : j = i
    · subst hj; simp [unit]; omega
    · simp [unit, hj]
  · rw [len_cntS, hcard, len_unit]
  · rw [← hk, cntS_Pb_erase, add_comm]; exact hW

/-- On `E` (and `ℓ ≥ 2`), the two prescribed edges have no common label. -/
theorem good_disjoint (hℓ : 2 ≤ ℓ) (hG : Good ℓ W m v a b) (hW : W (cnt a + unit v)) (i : X) :
    cnt a i = 0 ∨ cnt b i = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := exists_label (Nat.pos_of_ne_zero hc.1)
  obtain ⟨k', hk'⟩ := exists_label (Nat.pos_of_ne_zero hc.2)
  set S₁ := (Pa ℓ).erase (some (Sum.inl k))
  have hnot : some (Sum.inr k') ∉ S₁ := by simp [S₁, Pa]
  set S := insert (some (Sum.inr k')) S₁
  obtain ⟨k'', hk''⟩ : ∃ k'' : Fin ℓ, k'' ≠ k := by
    by_cases h0 : k = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  have hSa : S ≠ Pa ℓ := by
    intro h
    have : some (Sum.inr k') ∈ S := Finset.mem_insert_self _ _
    rw [h] at this
    simp [Pa] at this
  have hSb : S ≠ Pb ℓ := by
    intro h
    have : some (Sum.inl k'') ∈ S := by
      simp [S, S₁, Pa, hk'']
    rw [h] at this
    simp [Pb] at this
  have hcnt : cntS (mk v a b) S = unit v + cnt a := by
    rw [cntS_insert _ hnot, ← cntS_Pa_erase v a b k]
    change cntS (mk v a b) S₁ + unit (b k') = _
    rw [hk', hk]
  refine hG S hSa hSb 0 (fun _ => Nat.zero_le _) ?_ ?_
  · rw [hcnt, len_add, len_unit, len_cnt]; simp [len]; omega
  · rw [hcnt, add_zero, add_comm]; exact hW

/-! ### The exact count of ordered pairs of link edges -/

omit [DecidableEq X] in
/-- On `E`, the falling factorial of the list at `a + b` is `a! b!` (per label). -/
theorem descProd_sat {n c₁ c₂ : X → ℕ}
    (hsat : ∀ i, (0 < c₁ i ∨ 0 < c₂ i) → n i = c₁ i + c₂ i)
    (hdisj : ∀ i, c₁ i = 0 ∨ c₂ i = 0) :
    descProd n (c₁ + c₂) = descProd c₁ c₁ * descProd c₂ c₂ := by
  unfold descProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  rcases hdisj i with h1 | h2
  · rcases Nat.eq_zero_or_pos (c₂ i) with h2 | h2
    · simp [h1, h2]
    · rw [hsat i (Or.inr h2), h1]; simp
  · rcases Nat.eq_zero_or_pos (c₁ i) with h1 | h1
    · simp [h1, h2]
    · rw [hsat i (Or.inl h1), h2]; simp

open Classical in
/-- **The count of Lemma 4.2**: on `E`, the ordered pairs `(a, b)` of disjoint link edges are
counted at most `2 (ℓ!)²` times, and only when the link has two disjoint edges. -/
theorem sum_pairs_le (hℓ : 2 ≤ ℓ) (n : X → ℕ) (v : X) :
    ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
      (if W (cnt a + unit v) ∧ W (cnt b + unit v) ∧ Good ℓ W (n - (cnt a + cnt b)) v a b
        then (descProd n (cnt a + cnt b) : ℝ) else 0)
      ≤ 2 * (ℓ.factorial : ℝ) ^ 2 * (if TwoDisjoint ℓ W n v then 1 else 0) := by
  classical
  set P : (Fin ℓ → X) → (Fin ℓ → X) → Prop := fun a b =>
    W (cnt a + unit v) ∧ W (cnt b + unit v) ∧ Good ℓ W (n - (cnt a + cnt b)) v a b
  by_cases hex : ∃ a b, P a b ∧ cnt a + cnt b ≤ n
  swap
  · push Not at hex
    have : ∀ a b, (if P a b then (descProd n (cnt a + cnt b) : ℝ) else 0) = 0 := by
      intro a b
      by_cases hP : P a b
      · simp only [hP, ↓reduceIte, descProd_eq_zero (hex a b hP), Nat.cast_zero]
      · simp only [hP, ↓reduceIte]
    simp only [P] at this
    simp only [this, Finset.sum_const_zero]
    split_ifs <;> positivity
  obtain ⟨a₀, b₀, ⟨hWa₀, hWb₀, hG₀⟩, hle₀⟩ := hex
  set c₁ := cnt a₀
  set c₂ := cnt b₀
  set m₀ := n - (c₁ + c₂)
  have hn : n = m₀ + (c₁ + c₂) := by
    funext i; have : (c₁ + c₂) i ≤ n i := hle₀ i
    simp only [m₀, Pi.add_apply, Pi.sub_apply] at this ⊢; omega
  have hTD : TwoDisjoint ℓ W n v :=
    ⟨c₁, c₂, hle₀, ⟨fun i => le_trans (Nat.le_add_right _ _) (hle₀ i), len_cnt a₀, hWa₀⟩,
      ⟨fun i => le_trans (Nat.le_add_left _ _) (hle₀ i), len_cnt b₀, hWb₀⟩⟩
  have hdisj₀ := good_disjoint hℓ hG₀ hWa₀
  have hsat : ∀ i, (0 < c₁ i ∨ 0 < c₂ i) → n i = c₁ i + c₂ i := by
    intro i hi
    have hm : m₀ i = 0 := by
      rcases hi with hi | hi
      · exact good_sat_a hG₀ hWa₀ hi
      · exact good_sat_b hG₀ hWb₀ hi
    rw [hn]; simp [hm]
  have hdp := descProd_sat hsat hdisj₀
  have hne : c₁ ≠ c₂ := by
    intro h
    obtain ⟨i, hi⟩ : ∃ i, 0 < c₁ i := by
      by_contra hc; push Not at hc
      have : len c₁ = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (hc i)
      rw [len_cnt] at this; omega
    have h1' : c₁ i = 0 ∨ c₂ i = 0 := hdisj₀ i
    rcases h1' with h1 | h2
    · omega
    · rw [h] at hi; omega
  -- every contributing pair is `(c₁, c₂)` or `(c₂, c₁)`
  have hterm : ∀ a b, (if P a b then (descProd n (cnt a + cnt b) : ℝ) else 0)
      ≤ ((if cnt a = c₁ then (descProd c₁ c₁ : ℝ) else 0) *
          (if cnt b = c₂ then (descProd c₂ c₂ : ℝ) else 0))
        + ((if cnt a = c₂ then (descProd c₂ c₂ : ℝ) else 0) *
          (if cnt b = c₁ then (descProd c₁ c₁ : ℝ) else 0)) := by
    intro a b
    have hR : 0 ≤ ((if cnt a = c₁ then (descProd c₁ c₁ : ℝ) else 0) *
          (if cnt b = c₂ then (descProd c₂ c₂ : ℝ) else 0))
        + ((if cnt a = c₂ then (descProd c₂ c₂ : ℝ) else 0) *
          (if cnt b = c₁ then (descProd c₁ c₁ : ℝ) else 0)) := by
      have h1 : (0 : ℝ) ≤ descProd c₁ c₁ := by positivity
      have h2 : (0 : ℝ) ≤ descProd c₂ c₂ := by positivity
      refine add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;> split_ifs <;>
        first | assumption | exact le_rfl
    by_cases hP : P a b
    swap
    · simp only [hP, ↓reduceIte]; exact hR
    by_cases hab : cnt a + cnt b ≤ n
    swap
    · simp only [hP, ↓reduceIte, descProd_eq_zero hab, Nat.cast_zero]; exact hR
    obtain ⟨hWa, hWb, hG⟩ := hP
    have hP' : P a b := ⟨hWa, hWb, hG⟩
    simp only [hP', ↓reduceIte]
    have hn' : n = m₀ + (c₁ + c₂) := hn
    have ha : cnt a = c₁ ∨ cnt a = c₂ :=
      good_link hG₀ (hn' ▸ fun i => le_trans (Nat.le_add_right _ _) (hab i)) (len_cnt a) hWa
    have hb : cnt b = c₁ ∨ cnt b = c₂ :=
      good_link hG₀ (hn' ▸ fun i => le_trans (Nat.le_add_left _ _) (hab i)) (len_cnt b) hWb
    have hdisj := good_disjoint hℓ hG hWa
    have hab' : cnt a ≠ cnt b := by
      intro h
      obtain ⟨i, hi⟩ : ∃ i, 0 < cnt a i := by
        by_contra hc; push Not at hc
        have : len (cnt a) = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (hc i)
        rw [len_cnt] at this; omega
      rcases hdisj i with h1 | h2
      · omega
      · rw [h] at hi; omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab'
    · rw [ha, hb, hdp]; simp [hne]
    · rw [ha, hb, add_comm, hdp]; simp [hne, Ne.symm hne]; ring_nf; rfl
    · exact absurd (ha.trans hb.symm) hab'
  calc ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
        (if P a b then (descProd n (cnt a + cnt b) : ℝ) else 0)
      ≤ ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
        (((if cnt a = c₁ then (descProd c₁ c₁ : ℝ) else 0) *
          (if cnt b = c₂ then (descProd c₂ c₂ : ℝ) else 0))
        + ((if cnt a = c₂ then (descProd c₂ c₂ : ℝ) else 0) *
          (if cnt b = c₁ then (descProd c₁ c₁ : ℝ) else 0))) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = 2 * (ℓ.factorial : ℝ) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        have e1 := sum_ite_cnt_eq c₁ (len_cnt a₀)
        have e2 := sum_ite_cnt_eq c₂ (len_cnt b₀)
        have e1' : ∑ a : Fin ℓ → X, (if cnt a = c₁ then (descProd c₁ c₁ : ℝ) else 0)
            = ℓ.factorial := by rw [← e1]; push_cast; rfl
        have e2' : ∑ a : Fin ℓ → X, (if cnt a = c₂ then (descProd c₂ c₂ : ℝ) else 0)
            = ℓ.factorial := by rw [← e2]; push_cast; rfl
        rw [e1', e2']; ring
    _ = _ := by simp [hTD]

end

end Papers.turan_poisson_insertion
