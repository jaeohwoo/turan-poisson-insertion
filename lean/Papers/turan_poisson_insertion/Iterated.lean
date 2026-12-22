/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Endpoints

/-!
# Iterated insertion (equation (3.2)) and counting with falling factorials

A list is a count vector `n : X → ℕ`. For a tuple `y : Fin j → X` of labels, the number of
ordered `j`-tuples of distinct positions of `n` whose labels are `y₁, …, y_j` is
`descProd n (cnt y) = ∏ᵢ (nᵢ)_{(cnt y)ᵢ}` (a falling factorial in every label: the positions
carrying label `i` are chosen one after the other among the `nᵢ` positions of that label).
Hence the sum over ordered `j`-tuples of distinct positions in (3.2) is, in count form,
`∑_y descProd n (cnt y) · F(n - cnt y; y)`; we take this count form as the meaning of the
left side of (3.2). (`sum_descProd_cnt` checks the total count `(N)_j` of such tuples.)

Main results:
* `expect_descProd`: `E[(n)_d G(n - d)] = z^{|d|} xᵈ E[1(n + d ∈ S) G(n)]`, for a down-closed
  set `S` of feasible lists; this is (3.2) for a fixed multiset of inserted labels;
* `iterated_insertion`: equation (3.2) for tuples;
* `sum_descProd_cnt`: `∑_y (n)_{cnt y} = (N)_j`;
* tuple integrals `tint`, their Fubini and subset-splitting rules, and the Vandermonde
  expansion `descProd_add_cntS` of `(n + c)_{cnt b}` over the subsets of coordinates of `b`.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Count vectors of tuples and of sub-tuples -/

/-- The count vector of a tuple indexed by any finite type. -/
@[expose] def cntI {ι : Type*} [Fintype ι] (y : ι → X) : X → ℕ :=
  fun i => ∑ k, if y k = i then 1 else 0

/-- The count vector of the coordinates of `y` in `J`. -/
@[expose] def cntS {ι : Type*} (y : ι → X) (J : Finset ι) : X → ℕ :=
  fun i => ∑ k ∈ J, if y k = i then 1 else 0

omit [Fintype X] in
theorem cnt_eq_cntI {k : ℕ} (y : Fin k → X) : cnt y = cntI y := rfl

omit [Fintype X] in
theorem cntS_univ {ι : Type*} [Fintype ι] (y : ι → X) : cntS y univ = cntI y := rfl

omit [Fintype X] in
@[simp] theorem cntS_empty {ι : Type*} (y : ι → X) : cntS y ∅ = 0 := by
  funext i; simp [cntS]

omit [Fintype X] in
theorem cntS_insert {ι : Type*} [DecidableEq ι] (y : ι → X) {J : Finset ι} {k : ι}
    (hk : k ∉ J) : cntS y (insert k J) = cntS y J + unit (y k) := by
  funext i
  simp only [cntS, Finset.sum_insert hk, Pi.add_apply, unit, Pi.single_apply]
  by_cases h : y k = i
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

omit [Fintype X] in
theorem cntS_union {ι : Type*} [DecidableEq ι] (y : ι → X) {J K : Finset ι}
    (h : Disjoint J K) : cntS y (J ∪ K) = cntS y J + cntS y K := by
  funext i
  simp only [cntS, Finset.sum_union h, Pi.add_apply]

omit [Fintype X] in
theorem cntS_sdiff_add {ι : Type*} [DecidableEq ι] (y : ι → X) {J T : Finset ι} (h : J ⊆ T) :
    cntS y J + cntS y (T \ J) = cntS y T := by
  rw [← cntS_union y Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

omit [Fintype X] in
theorem cntS_add_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → X) (J : Finset ι) :
    cntS y J + cntS y Jᶜ = cntI y := by
  rw [← cntS_union y disjoint_compl_right, Finset.union_compl, cntS_univ]

theorem len_cntS {ι : Type*} (y : ι → X) (J : Finset ι) : len (cntS y J) = J.card := by
  classical
  unfold len cntS
  rw [Finset.sum_comm]
  simp

theorem len_cntI {ι : Type*} [Fintype ι] (y : ι → X) : len (cntI y) = Fintype.card ι := by
  classical
  rw [← cntS_univ, len_cntS, Finset.card_univ]

theorem len_cnt {k : ℕ} (y : Fin k → X) : len (cnt y) = k := by
  rw [cnt_eq_cntI, len_cntI, Fintype.card_fin]

omit [Fintype X] in
theorem cntS_mono {ι : Type*} (y : ι → X) {J T : Finset ι} (h : J ⊆ T) :
    cntS y J ≤ cntS y T := fun _ =>
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

omit [Fintype X] in
theorem cntS_subtype {ι : Type*} (y : ι → X) (J : Finset ι) :
    cntS y J = cntI (fun k : {k // k ∈ J} => y k) := by
  funext i
  simp only [cntS, cntI]
  exact (Finset.sum_subtype J (fun _ => Iff.rfl) (fun k => if y k = i then 1 else 0))

omit [Fintype X] in
theorem cntS_compl_subtype {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → X) (J : Finset ι) :
    cntS y Jᶜ = cntI (fun k : {k // k ∉ J} => y k) := by
  funext i
  simp only [cntS, cntI]
  exact (Finset.sum_subtype Jᶜ (fun k => Finset.mem_compl) (fun k => if y k = i then 1 else 0))

omit [Fintype X] in
/-- A sub-multiset of the labels of `T` is the label multiset of a subset of `T`. -/
theorem exists_cntS_eq {ι : Type*} (y : ι → X) (T : Finset ι) :
    ∀ e : X → ℕ, e ≤ cntS y T → ∃ S ⊆ T, cntS y S = e := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro e he
    refine ⟨∅, le_rfl, ?_⟩
    funext i
    have := he i
    simp only [cntS_empty, Pi.zero_apply] at this ⊢
    omega
  | @insert k T hk ih =>
    intro e he
    rw [cntS_insert y hk] at he
    by_cases hle : e ≤ cntS y T
    · obtain ⟨S, hS, hSe⟩ := ih e hle
      exact ⟨S, hS.trans (Finset.subset_insert _ _), hSe⟩
    · have hpos : 0 < e (y k) := by
        by_contra h0
        apply hle
        intro i
        have := he i
        by_cases hi : i = y k
        · rw [hi, Nat.eq_zero_of_not_pos h0]; exact Nat.zero_le _
        · simpa [unit, Pi.single_apply, hi] using this
      have hle' : e - unit (y k) ≤ cntS y T := by
        intro i
        have := he i
        by_cases hi : i = y k
        · subst hi; simp [unit] at this ⊢; omega
        · simpa [unit, Pi.single_apply, hi] using this
      obtain ⟨S, hS, hSe⟩ := ih _ hle'
      have hkS : k ∉ S := fun h => hk (hS h)
      refine ⟨insert k S, Finset.insert_subset_insert k hS, ?_⟩
      rw [cntS_insert y hkS, hSe, sub_unit_add_unit e _ hpos]

omit [Fintype X] [DecidableEq X] in
/-- Every `e ≤ m + c` splits as `e = e₁ + d` with `e₁ ≤ c` and `d ≤ m`. -/
theorem exists_split_le {e m c : X → ℕ} (h : e ≤ m + c) :
    ∃ e₁ d : X → ℕ, e₁ ≤ c ∧ d ≤ m ∧ e = e₁ + d := by
  refine ⟨e - m, e - (e - m), fun i => ?_, fun i => ?_, ?_⟩
  · have := h i; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; omega
  · simp only [Pi.sub_apply]; omega
  · funext i; simp only [Pi.sub_apply, Pi.add_apply]; omega

/-! ### Falling factorials -/

/-- `(n)_d = ∏ᵢ (nᵢ)_{(dᵢ)}`, the number of ordered ways to choose distinct positions of `n`
with label multiset `d`. -/
@[expose] def descProd (n d : X → ℕ) : ℕ := ∏ i, (n i).descFactorial (d i)

omit [DecidableEq X] in
theorem descProd_ne_zero {n d : X → ℕ} : descProd n d ≠ 0 ↔ d ≤ n := by
  unfold descProd
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, ne_eq, Nat.descFactorial_eq_zero_iff_lt, not_lt]
  rfl

omit [DecidableEq X] in
theorem descProd_eq_zero {n d : X → ℕ} (h : ¬ d ≤ n) : descProd n d = 0 := by
  by_contra h'
  exact h (descProd_ne_zero.1 h')

omit [DecidableEq X] in
theorem descProd_mono {n n' : X → ℕ} (h : n ≤ n') (d : X → ℕ) :
    descProd n d ≤ descProd n' d :=
  Finset.prod_le_prod fun i _ => Nat.descFactorial_le _ (h i)

omit [DecidableEq X] in
@[simp] theorem descProd_zero (n : X → ℕ) : descProd n 0 = 1 := by simp [descProd]

omit [DecidableEq X] in
theorem descProd_self_pos (c : X → ℕ) : 0 < descProd c c :=
  Nat.pos_of_ne_zero (descProd_ne_zero.2 le_rfl)

theorem descProd_add_unit (n d : X → ℕ) (a : X) :
    descProd n (d + unit a) = (n a - d a) * descProd n d := by
  unfold descProd
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase univ (fun i => (n i).descFactorial (d i)) (Finset.mem_univ a)]
  have hrest : ∏ i ∈ univ.erase a, (n i).descFactorial ((d + unit a) i)
      = ∏ i ∈ univ.erase a, (n i).descFactorial (d i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have : i ≠ a := Finset.ne_of_mem_erase hi
    simp [unit, this]
  rw [hrest]
  simp only [Pi.add_apply, unit, Pi.single_eq_same, Nat.descFactorial_succ]
  ring

omit [DecidableEq X] in
theorem len_sub_add {d c : X → ℕ} (h : d ≤ c) : len (c - d) + len d = len c := by
  unfold len
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : d i ≤ c i := h i
  simp only [Pi.sub_apply]
  omega

/-- **The number of ordered tuples of distinct positions**: `∑_{y ∈ X^k} (c)_{cnt y} = (N)_k`
with `N = len c`. -/
theorem sum_descProd_cnt (c : X → ℕ) (k : ℕ) :
    ∑ y : Fin k → X, descProd c (cnt y) = (len c).descFactorial k := by
  induction k with
  | zero =>
    have hc : ∀ y : Fin 0 → X, cnt y = 0 := fun y => by funext i; simp [cnt]
    simp [hc]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (a : X) (y : Fin k → X), descProd c (cnt ((Fin.consEquiv fun _ => X) (a, y)))
        = (c a - cnt y a) * descProd c (cnt y) := by
      intro a y
      change descProd c (cnt (Fin.cons a y : Fin (k + 1) → X)) = _
      rw [cnt_cons, descProd_add_unit]
    simp_rw [e]
    rw [Finset.sum_comm]
    have hin : ∀ y : Fin k → X, ∑ a, (c a - cnt y a) * descProd c (cnt y)
        = (len c - k) * descProd c (cnt y) := by
      intro y
      rw [← Finset.sum_mul]
      by_cases hy : cnt y ≤ c
      · congr 1
        have h1 := len_sub_add hy
        rw [len_cnt] at h1
        have h2 : len (c - cnt y) = ∑ a, (c a - cnt y a) := rfl
        omega
      · rw [descProd_eq_zero hy]; simp
    simp_rw [hin, ← Finset.mul_sum, ih, Nat.descFactorial_succ]

theorem descProd_cnt_eq (c : X → ℕ) {k : ℕ} (hc : len c = k) (y : Fin k → X) :
    descProd c (cnt y) = if cnt y = c then descProd c c else 0 := by
  by_cases h : cnt y = c
  · simp [h]
  · simp only [h, ite_false]
    by_contra hne
    exact h (eq_of_le_of_len_eq (descProd_ne_zero.1 hne) (by rw [len_cnt, hc]))

/-- The `k!` orderings: `∑_{y ∈ X^k} 1[cnt y = c] (c)_c = k!` for `len c = k`. -/
theorem sum_ite_cnt_eq (c : X → ℕ) {k : ℕ} (hc : len c = k) :
    ∑ y : Fin k → X, (if cnt y = c then descProd c c else 0) = k.factorial := by
  subst hc
  rw [← Nat.descFactorial_self, ← sum_descProd_cnt c (len c)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [descProd_cnt_eq c rfl y]

/-- If `d ≤ n` has length `k` and `f ≥ 0` with `f d ≥ 1`, then
`k! ≤ ∑_{y ∈ X^k} (n)_{cnt y} f(cnt y)`. -/
theorem factorial_le_sum_descProd {n d : X → ℕ} {k : ℕ} (hd : d ≤ n) (hk : len d = k)
    (f : (X → ℕ) → ℝ) (hf : ∀ c, 0 ≤ f c) (hfd : 1 ≤ f d) :
    (k.factorial : ℝ) ≤ ∑ y : Fin k → X, (descProd n (cnt y) : ℝ) * f (cnt y) := by
  have h1 : (k.factorial : ℝ) = ∑ y : Fin k → X,
      (if cnt y = d then (descProd d d : ℝ) else 0) := by
    rw [← sum_ite_cnt_eq d hk]; push_cast; rfl
  rw [h1]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : cnt y = d
  · simp only [h, ite_true]
    have : (descProd d d : ℝ) ≤ descProd n d := by exact_mod_cast descProd_mono hd d
    have h0 : (0 : ℝ) ≤ descProd d d := by positivity
    nlinarith
  · simp only [h, ite_false]
    exact mul_nonneg (by positivity) (hf _)

theorem exists_cnt_eq (d : X → ℕ) {k : ℕ} (hk : len d = k) : ∃ y : Fin k → X, cnt y = d := by
  by_contra h
  push Not at h
  have h1 := sum_ite_cnt_eq d hk
  have h2 : ∑ y : Fin k → X, (if cnt y = d then descProd d d else 0) = 0 :=
    Finset.sum_eq_zero fun y _ => by simp [h y]
  have := Nat.factorial_pos k
  omega

/-! ### Tuple integrals -/

section tint

variable (x : X → ℝ)

/-- The integral `∫ G(cnt y) dx^{⊗k}(y)` of a function of the label multiset of `k` labels. -/
@[expose] noncomputable def tint (k : ℕ) (G : (X → ℕ) → ℝ) : ℝ :=
  ∑ y : Fin k → X, (∏ i, x (y i)) * G (cnt y)

theorem sum_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] (G : (X → ℕ) → ℝ) :
    ∑ y : ι → X, (∏ k, x (y k)) * G (cntI y) = tint x (Fintype.card ι) G := by
  unfold tint
  let e := Fintype.equivFin ι
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl X)) _ _ fun y => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.id_comp]
  congr 1
  · exact (e.symm.prod_comp (fun k => x (y k))).symm
  · congr 1
    funext i
    simp only [cnt, cntI]
    exact (e.symm.sum_comp (fun k => if y k = i then 1 else 0)).symm

theorem sum_descProd_cntI {ι : Type*} [Fintype ι] [DecidableEq ι] (c : X → ℕ) :
    ∑ y : ι → X, descProd c (cntI y) = (len c).descFactorial (Fintype.card ι) := by
  rw [← sum_descProd_cnt c]
  let e := Fintype.equivFin ι
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl X)) _ _ fun y => ?_
  change descProd c (cntI y) = descProd c (cnt (fun k => y (e.symm k)))
  congr 1
  funext i
  simp only [cnt, cntI]
  exact (e.symm.sum_comp (fun k => if y k = i then 1 else 0)).symm

omit [Fintype X] [DecidableEq X] in
theorem sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) {M : Type*}
    [AddCommMonoid M] [Fintype X] (Φ : ({k // k ∈ J} → X) → ({k // k ∉ J} → X) → M) :
    ∑ b : ι → X, Φ (fun k => b k) (fun k => b k) = ∑ b₁, ∑ b₂, Φ b₁ b₂ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => X)) _ _ fun b => rfl

theorem card_subtype_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    Fintype.card {k // k ∉ J} = Fintype.card ι - J.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

omit [Fintype X] [DecidableEq X] in
theorem prod_subtype_eq {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    ∏ k ∈ J, f k = ∏ k : {k // k ∈ J}, f k :=
  Finset.prod_subtype J (fun _ => Iff.rfl) f

omit [Fintype X] [DecidableEq X] in
theorem prod_compl_subtype_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (f : ι → ℝ) : ∏ k ∈ Jᶜ, f k = ∏ k : {k // k ∉ J}, f k :=
  Finset.prod_subtype Jᶜ (fun _ => Finset.mem_compl) f

/-- **Splitting a tuple integral** along a subset `J` of the coordinates. -/
theorem tint_split {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (G : (X → ℕ) → (X → ℕ) → ℝ) :
    ∑ b : ι → X, (∏ k, x (b k)) * G (cntS b J) (cntS b Jᶜ)
      = tint x J.card (fun c => tint x (Fintype.card ι - J.card) (fun d => G c d)) := by
  have h := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => X))
    (fun b => (∏ k, x (b k)) * G (cntS b J) (cntS b Jᶜ))
    (fun p => (∏ k, x (p.1 k)) * ((∏ k, x (p.2 k)) * G (cntI p.1) (cntI p.2))) (fun b => by
      change _ = (∏ k : {k // k ∈ J}, x (b k)) * ((∏ k : {k // k ∉ J}, x (b k)) *
        G (cntI fun k : {k // k ∈ J} => b k) (cntI fun k : {k // k ∉ J} => b k))
      rw [← cntS_subtype, ← cntS_compl_subtype, ← prod_subtype_eq J (fun k => x (b k)),
        ← prod_compl_subtype_eq J (fun k => x (b k)),
        ← Finset.prod_mul_prod_compl J (fun k => x (b k))]
      ring)
  rw [h, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_reindex x (ι := {k // k ∉ J}), card_subtype_not_mem]
  rw [sum_reindex x (ι := {k // k ∈ J}) (fun c => tint x (Fintype.card ι - J.card)
    (fun d => G c d)), Fintype.card_coe]

omit [Fintype X] in
theorem cnt_append {a b : ℕ} (c : Fin a → X) (d : Fin b → X) :
    cnt (Fin.append c d) = cnt c + cnt d := by
  funext i
  simp only [cnt, Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **Fubini** for tuple integrals. -/
theorem tint_add (a b : ℕ) (G : (X → ℕ) → ℝ) :
    tint x (a + b) G = tint x a (fun c => tint x b (fun d => G (c + d))) := by
  unfold tint
  rw [← Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => (∏ i, x (Fin.append p.1 p.2 i))
    * G (cnt (Fin.append p.1 p.2))) _ (fun p => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, cnt_append]
  ring

theorem tint_succ (k : ℕ) (G : (X → ℕ) → ℝ) :
    tint x (k + 1) G = ∑ a, x a * tint x k (fun c => G (c + unit a)) := by
  unfold tint
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∏ j, x ((Fin.cons a y : Fin (k + 1) → X) j)) * G (cnt (Fin.cons a y : Fin (k + 1) → X))
    = _
  rw [Fin.prod_univ_succ, cnt_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem tint_zero (G : (X → ℕ) → ℝ) : tint x 0 G = G 0 := by
  have hc : ∀ y : Fin 0 → X, cnt y = 0 := fun y => by funext i; simp [cnt]
  simp [tint, hc]

theorem tint_one (G : (X → ℕ) → ℝ) : tint x 1 G = ∑ a, x a * G (unit a) := by
  rw [tint_succ]
  simp [tint_zero]

theorem tint_congr {k : ℕ} {G H : (X → ℕ) → ℝ} (h : ∀ c, len c = k → G c = H c) :
    tint x k G = tint x k H := by
  unfold tint
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h _ (len_cnt y)]

theorem tint_mono (hx : ∀ i, 0 ≤ x i) {k : ℕ} {G H : (X → ℕ) → ℝ}
    (h : ∀ c, len c = k → G c ≤ H c) : tint x k G ≤ tint x k H := by
  unfold tint
  refine Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_left (h _ (len_cnt y))
    (Finset.prod_nonneg fun i _ => hx _)

theorem tint_nonneg (hx : ∀ i, 0 ≤ x i) {k : ℕ} {G : (X → ℕ) → ℝ}
    (h : ∀ c, len c = k → 0 ≤ G c) : 0 ≤ tint x k G := by
  have := tint_mono x hx (G := fun _ => 0) h
  simpa [tint] using this

theorem tint_add_fun (k : ℕ) (G H : (X → ℕ) → ℝ) :
    tint x k (fun c => G c + H c) = tint x k G + tint x k H := by
  unfold tint
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem tint_sub_fun (k : ℕ) (G H : (X → ℕ) → ℝ) :
    tint x k (fun c => G c - H c) = tint x k G - tint x k H := by
  unfold tint
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem tint_mul_left (k : ℕ) (a : ℝ) (G : (X → ℕ) → ℝ) :
    tint x k (fun c => a * G c) = a * tint x k G := by
  unfold tint
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem tint_const (hsum : ∑ i, x i = 1) (k : ℕ) (a : ℝ) : tint x k (fun _ => a) = a := by
  unfold tint
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun _ : Fin k => x)]
  simp [hsum]

theorem tint_comm (a b : ℕ) (G : (X → ℕ) → (X → ℕ) → ℝ) :
    tint x a (fun c => tint x b (fun d => G c d))
      = tint x b (fun d => tint x a (fun c => G c d)) := by
  unfold tint
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring

end tint

/-! ### Products of label weights -/

theorem prod_pow_cntI {ι : Type*} [Fintype ι] (x : X → ℝ) (y : ι → X) :
    ∏ i, x i ^ cntI y i = ∏ k, x (y k) := by
  unfold cntI
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : ∀ i, x i ^ (if y k = i then 1 else 0) = if y k = i then x i else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_eq]
  simp

theorem prod_pow_cnt (x : X → ℝ) {k : ℕ} (y : Fin k → X) :
    ∏ i, x i ^ cnt y i = ∏ j, x (y j) := prod_pow_cntI x y

theorem prod_pow_cntS {ι : Type*} (x : X → ℝ) (y : ι → X) (J : Finset ι) :
    ∏ i, x i ^ cntS y J i = ∏ k ∈ J, x (y k) := by
  unfold cntS
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : ∀ i, x i ^ (if y k = i then 1 else 0) = if y k = i then x i else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_eq]
  simp

/-! ### The Vandermonde expansion over subsets of coordinates -/

/-- `(n + c)_{cnt b} = ∑_{J ⊆ T} (c)_{cnt b|_J} (n)_{cnt b|_{T \ J}}`: each coordinate of `b`
is matched either with a position of `c` (if it lies in `J`) or with a position of `n`. -/
theorem descProd_add_cntS {ι : Type*} [DecidableEq ι] (n c : X → ℕ) (b : ι → X)
    (T : Finset ι) :
    descProd (n + c) (cntS b T)
      = ∑ J ∈ T.powerset, descProd c (cntS b J) * descProd n (cntS b (T \ J)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hk ih =>
    rw [Finset.sum_powerset_insert hk, cntS_insert b hk, descProd_add_unit, ih,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.mem_powerset] at hJ
    have hkJ : k ∉ J := fun h => hk (hJ h)
    rw [Finset.insert_sdiff_of_notMem _ hkJ, cntS_insert b (fun h => hk (Finset.mem_sdiff.1 h).1),
      Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hk, cntS_insert b hkJ,
      descProd_add_unit, descProd_add_unit]
    have hsplit := cntS_sdiff_add b hJ
    set A := descProd c (cntS b J)
    set B := descProd n (cntS b (T \ J))
    rcases Nat.eq_zero_or_pos A with hA | hA
    · rw [hA]; ring
    rcases Nat.eq_zero_or_pos B with hB | hB
    · rw [hB]; ring
    have h1 : cntS b J (b k) ≤ c (b k) := descProd_ne_zero.1 hA.ne' (b k)
    have h2 : cntS b (T \ J) (b k) ≤ n (b k) := descProd_ne_zero.1 hB.ne' (b k)
    have h3 : cntS b T (b k) = cntS b J (b k) + cntS b (T \ J) (b k) := by
      rw [← hsplit]; rfl
    have h4 : (n + c) (b k) - cntS b T (b k)
        = (n (b k) - cntS b (T \ J) (b k)) + (c (b k) - cntS b J (b k)) := by
      simp only [Pi.add_apply]; omega
    rw [h4]
    ring

/-! ### Insertion of a fixed multiset of labels -/

omit [DecidableEq X] in
theorem wt_add_descProd (z : ℝ) (x : X → ℝ) (m d : X → ℕ) :
    wt z x (m + d) * descProd (m + d) d = z ^ len d * (∏ i, x i ^ d i) * wt z x m := by
  unfold wt descProd len
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left (d i) (m i))
  rw [Nat.add_sub_cancel] at h
  have h' : ((m i).factorial : ℝ) * ((m i + d i).descFactorial (d i) : ℝ)
      = ((m i + d i).factorial : ℝ) := by exact_mod_cast h
  simp only [Pi.add_apply]
  rw [← h']
  have hf : ((m i).factorial : ℝ) ≠ 0 := by positivity
  have hd : ((m i + d i).descFactorial (d i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_left _ _)).ne'
  field_simp
  ring

section expectation

variable {S : Finset (X → ℕ)} {x : X → ℝ}

omit [DecidableEq X] in
/-- **Insertion of a multiset of labels**: for a set `S` of lists closed under deletion,
`E[(n)_d G(n - d)] = z^{|d|} xᵈ E[1(n + d ∈ S) G(n)]`. -/
theorem expect_descProd (hS : ∀ n d, n + d ∈ S → n ∈ S) (z : ℝ) (d : X → ℕ)
    (G : (X → ℕ) → ℝ) :
    expect S x z (fun n => (descProd n d : ℝ) * G (n - d))
      = z ^ len d * (∏ i, x i ^ d i) * expect S x z (fun n => if n + d ∈ S then G n else 0) := by
  classical
  unfold expect
  rw [mul_div_assoc']
  congr 1
  have hL : ∑ n ∈ S, wt z x n * ((descProd n d : ℝ) * G (n - d))
      = ∑ n ∈ S.filter (fun n => d ≤ n), wt z x n * ((descProd n d : ℝ) * G (n - d)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · simp [descProd_eq_zero h]
  have hR : ∑ m ∈ S, wt z x m * (if m + d ∈ S then G m else 0)
      = ∑ m ∈ S.filter (fun m => m + d ∈ S), wt z x m * G m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [hL, hR, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun m => m + d) (fun n => n - d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.2, fun i => Nat.le_add_left _ _⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    have e : n - d + d = n := by
      funext i; have : d i ≤ n i := hn.2 i; simp only [Pi.add_apply, Pi.sub_apply]; omega
    rw [e]
    exact ⟨hS _ _ (e.symm ▸ hn.1), hn.1⟩
  · intro m _; funext i; simp
  · intro n hn
    simp only [Finset.mem_filter] at hn
    funext i; have : d i ≤ n i := hn.2 i; simp only [Pi.add_apply, Pi.sub_apply]; omega
  · intro m _
    have e : m + d - d = m := by funext i; simp
    rw [e]
    have h := wt_add_descProd z x m d
    linear_combination (-(G m)) * h

omit [DecidableEq X] in
theorem expect_sum {ι : Type*} (s : Finset ι) (z : ℝ) (f : ι → (X → ℕ) → ℝ) :
    expect S x z (fun n => ∑ y ∈ s, f y n) = ∑ y ∈ s, expect S x z (f y) := by
  unfold expect
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- **Equation (3.2)**, iterated insertion of `j` labels, in count form. -/
theorem iterated_insertion (hS : ∀ n d, n + d ∈ S → n ∈ S) (z : ℝ) (j : ℕ)
    (F : (X → ℕ) → (Fin j → X) → ℝ) :
    expect S x z (fun n => ∑ y : Fin j → X, (descProd n (cnt y) : ℝ) * F (n - cnt y) y)
      = z ^ j * ∑ y : Fin j → X, (∏ k, x (y k)) *
          expect S x z (fun n => if n + cnt y ∈ S then F n y else 0) := by
  rw [expect_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [expect_descProd hS z (cnt y) (fun m => F m y), len_cnt, cnt_eq_cntI, prod_pow_cntI]
  ring

end expectation

end

end Papers.turan_poisson_insertion
