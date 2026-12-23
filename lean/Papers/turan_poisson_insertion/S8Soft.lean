/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Defs
public import Papers.turan_poisson_insertion.Lemma32

/-!
# Soft pair penalties (Section 8.1): the model

A history `ℋ` is a list of pairs `(v, s_v)`. The Gibbs weight of a feasible list is multiplied
by `∏_{(v,s_v) ∈ ℋ} ∏_{i<j} (1 - s_v W(v,y_i,y_j))`. Since `W ∈ {0,1}`, the inner product is
`(1 - s_v)^{P_v(n)}`, where `P_v(n)` (`pc`) is the number of unordered pairs of positions of `n`
completing `v` to a forbidden triple. Strengths are clamped to `[0,1]` (`cl`), which changes
nothing for the strengths `s_v ∈ [0,1]` of the paper and makes every quantity defined for all
real arguments.

Main results:
* `two_pc`: `2 P_v(n) = ∑_{a,b} (n)_{(a,b)} W(v,a,b)` (ordered pairs of distinct positions);
* `pc_add_unit`: `P_v(n + e_c) = P_v(n) + L_{v,c}(n)`, `L_{v,c}(n) = #{i : W(v,c,y_i)}`;
* `add_unit_mem_iff`: for feasible `n`, `n + e_a` is feasible iff `P_a(n) = 0`;
* `Zh_pos`, `one_le_Zh`, `Zh_le`: `1 ≤ Z(ℋ) ≤ Z(∅)`;
* `sum_count_le`: expected counts under every history are at most `z x_i`;
* `sum_descProd_pair`: the shift of a pair of positions.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ) (z : ℝ)

open Classical in
/-- `W(v,a,b) ∈ {0,1}` as a natural number. -/
@[expose] noncomputable def Wn (v a b : X) : ℕ := if W (unit v + unit a + unit b) then 1 else 0

/-- An auxiliary linear order on the labels. -/
@[expose] noncomputable def rk (a : X) : ℕ := (Fintype.equivFin X a : ℕ)

open Classical in
/-- `P_v(n)`: the number of unordered pairs of positions of `n` completing `v`. -/
@[expose] noncomputable def pc (v : X) (n : X → ℕ) : ℕ :=
  ∑ a, (n a).choose 2 * Wn W v a a + ∑ a, ∑ b, if rk a < rk b then n a * n b * Wn W v a b else 0

/-- `L_{v,a}(n)`: the number of positions `y_i` of `n` with `W(v,a,y_i) = 1`. -/
@[expose] noncomputable def Lc (v a : X) (n : X → ℕ) : ℕ := ∑ y, n y * Wn W v a y

/-- Clamping of a strength to `[0,1]`. -/
@[expose] noncomputable def cl (s : ℝ) : ℝ := max 0 (min 1 s)

/-- The penalty factor `∏_{(v,s) ∈ ℋ} (1 - s)^{P_v(n)}`. -/
@[expose] noncomputable def Φ (ℋ : List (X × ℝ)) (n : X → ℕ) : ℝ :=
  (ℋ.map fun e => (1 - cl e.2) ^ pc W e.1 n).prod

/-- The partition function `Z(ℋ)`. -/
@[expose] noncomputable def Zh (ℋ : List (X × ℝ)) : ℝ := ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n

/-- `w_ℋ(c) = Z(ℋ + c₁)/Z(ℋ)`. -/
@[expose] noncomputable def wh (ℋ : List (X × ℝ)) (c : X) : ℝ :=
  Zh W x z (ℋ ++ [(c, 1)]) / Zh W x z ℋ

variable {W x z}

/-! ### Elementary facts -/

theorem cl_nonneg (s : ℝ) : 0 ≤ cl s := le_max_left _ _

theorem cl_le_one (s : ℝ) : cl s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cl_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : cl s = s := by
  unfold cl; rw [min_eq_right h1, max_eq_right h0]

theorem cl_one : cl 1 = 1 := cl_of_mem zero_le_one le_rfl

@[fun_prop]
theorem continuous_cl : Continuous cl := by unfold cl; fun_prop

omit [Fintype X] in
theorem Wn_cast (v a b : X) : (Wn W v a b : ℝ) = Wt W v a b := by
  unfold Wn Wt Wi; split_ifs <;> simp

omit [Fintype X] in
theorem Wn_le_one (v a b : X) : Wn W v a b ≤ 1 := by unfold Wn; split_ifs <;> simp

omit [Fintype X] in
theorem Wn_swap23 (v a b : X) : Wn W v a b = Wn W v b a := by
  unfold Wn; rw [add_assoc, add_comm (unit a), ← add_assoc]

omit [Fintype X] in
theorem Wn_swap12 (v a b : X) : Wn W v a b = Wn W a v b := by
  unfold Wn; rw [add_comm (unit v)]

omit [DecidableEq X] in
theorem rk_inj {a b : X} (h : rk a = rk b) : a = b := by
  unfold rk at h
  exact (Fintype.equivFin X).injective (Fin.ext h)

/-- `(n)_{(a,b)}`, the number of ordered pairs of distinct positions with labels `(a,b)`. -/
theorem descProd_pair (n : X → ℕ) (a b : X) :
    (descProd n (unit a + unit b) : ℝ) = n a * n b - if a = b then (n a : ℝ) else 0 := by
  unfold descProd
  by_cases hab : a = b
  · subst hab
    rw [Fintype.prod_eq_single a (fun i hi => by simp [unit, hi])]
    have : (unit a + unit a) a = 2 := by simp [unit]
    rw [this, Nat.descFactorial_succ, Nat.descFactorial_one]
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (n a) with h0 | hp
    · simp [h0]
    · push_cast [Nat.cast_sub (show 1 ≤ n a from hp)]; ring
  · rw [← Finset.prod_subset (Finset.subset_univ {a, b}) (fun i _ hi => ?_),
      Finset.prod_pair hab]
    · have ha : (unit a + unit b) a = 1 := by simp [unit, hab]
      have hb : (unit a + unit b) b = 1 := by simp [unit, Ne.symm hab]
      rw [ha, hb]; simp [hab]
    · have hia : i ≠ a := fun e => hi (by simp [e])
      have hib : i ≠ b := fun e => hi (by simp [e])
      have : (unit a + unit b) i = 0 := by simp [unit, hia, hib]
      simp [this]

/-- `2 P_v(n) = ∑_{a,b} (n_a n_b - δ_{ab} n_a) W(v,a,b)`. -/
theorem two_pc (v : X) (n : X → ℕ) :
    2 * (pc W v n : ℝ)
      = ∑ a, ∑ b, ((n a : ℝ) * n b - if a = b then (n a : ℝ) else 0) * Wt W v a b := by
  set F : X → X → ℝ := fun a b => ((n a : ℝ) * n b - if a = b then (n a : ℝ) else 0)
    * Wt W v a b with hF
  have split : ∀ a b, F a b = (if rk a < rk b then F a b else 0)
      + (if rk b < rk a then F a b else 0) + (if a = b then F a b else 0) := by
    intro a b
    rcases lt_trichotomy (rk a) (rk b) with h | h | h
    · have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      simp [h, hne, not_lt.2 h.le]
    · have := rk_inj h; subst this; simp
    · have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      simp [h, hne, not_lt.2 h.le]
  have hsym : ∀ a b, F a b = F b a := by
    intro a b
    simp only [hF]
    rw [Wt_swap23]
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [hab, Ne.symm hab, ↓reduceIte, sub_zero]; ring
  have e1 : ∑ a, ∑ b, F a b = 2 * ∑ a, ∑ b, (if rk a < rk b then F a b else 0)
      + ∑ a, F a a := by
    have : ∑ a, ∑ b, F a b = ∑ a, ∑ b, (if rk a < rk b then F a b else 0)
        + ∑ a, ∑ b, (if rk b < rk a then F a b else 0)
        + ∑ a, ∑ b, (if a = b then F a b else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => split a b
    rw [this, Finset.sum_comm (f := fun a b => if rk b < rk a then F a b else 0)]
    have h3 : ∑ a, ∑ b, (if a = b then F a b else 0) = ∑ a, F a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_ite_eq]; simp
    rw [h3]
    have h2 : ∑ y, ∑ x_1, (if rk y < rk x_1 then F x_1 y else 0)
        = ∑ a, ∑ b, (if rk a < rk b then F a b else 0) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym]
    rw [h2]; ring
  change 2 * (pc W v n : ℝ) = ∑ a, ∑ b, F a b
  rw [e1]
  have hA : 2 * ∑ a, ((n a).choose 2 : ℝ) * (Wn W v a a : ℝ) = ∑ a, F a a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.cast_choose_two, Wn_cast]
    simp only [hF, ↓reduceIte]
    ring
  have hB : ∑ a, ∑ b, (if rk a < rk b then (n a : ℝ) * n b * (Wn W v a b : ℝ) else 0)
      = ∑ a, ∑ b, (if rk a < rk b then F a b else 0) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      simp only [hF, hne, ↓reduceIte, Wn_cast]; ring
    · rfl
  unfold pc
  push_cast
  linarith

/-- `2 P_v(n) = ∑_{a,b} (n)_{(a,b)} W(v,a,b)`. -/
theorem two_pc_descProd (v : X) (n : X → ℕ) :
    2 * (pc W v n : ℝ) = ∑ a, ∑ b, (descProd n (unit a + unit b) : ℝ) * Wt W v a b := by
  rw [two_pc]
  simp_rw [descProd_pair]

omit [Fintype X] in
theorem cast_add_unit (n : X → ℕ) (c a : X) :
    (((n + unit c) a : ℕ) : ℝ) = n a + if a = c then 1 else 0 := by
  rw [add_unit_apply]; split_ifs <;> simp

theorem Lc_add_unit (v a c : X) (n : X → ℕ) :
    Lc W v a (n + unit c) = Lc W v a n + Wn W v a c := by
  unfold Lc
  simp_rw [add_unit_apply]
  have : ∀ y, (if y = c then n y + 1 else n y) * Wn W v a y
      = n y * Wn W v a y + if y = c then Wn W v a y else 0 := by
    intro y; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- `P_v(n + e_c) = P_v(n) + L_{v,c}(n)`. -/
theorem pc_add_unit (v c : X) (n : X → ℕ) : pc W v (n + unit c) = pc W v n + Lc W v c n := by
  have key : 2 * (pc W v (n + unit c) : ℝ) = 2 * (pc W v n : ℝ) + 2 * (Lc W v c n : ℝ) := by
    rw [two_pc, two_pc]
    simp_rw [cast_add_unit]
    have pt : ∀ a b, (((n a : ℝ) + if a = c then 1 else 0) * ((n b : ℝ) + if b = c then 1 else 0)
        - if a = b then ((n a : ℝ) + if a = c then 1 else 0) else 0) * Wt W v a b
        = ((n a : ℝ) * n b - if a = b then (n a : ℝ) else 0) * Wt W v a b
          + (if a = c then (n b : ℝ) * Wt W v a b else 0)
          + (if b = c then (n a : ℝ) * Wt W v a b else 0) := by
      intro a b
      by_cases ha : a = c
      · subst ha
        by_cases hb : b = a
        · subst hb; simp; ring
        · have : a ≠ b := fun e => hb e.symm
          simp [hb, this]; ring
      · by_cases hb : b = c
        · subst hb
          simp [ha]; ring
        · by_cases hab : a = b
          · subst hab; simp [ha]
          · simp [ha, hb, hab]
    simp only [pt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have : ∑ a, (n a : ℝ) * Wt W v a c = Lc W v c n := by
      unfold Lc; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Wn_cast, Wt_swap23]
    have h2 : ∑ b, (n b : ℝ) * Wt W v c b = Lc W v c n := by
      unfold Lc; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Wn_cast]
    have h1 : (∑ a, ∑ b, if a = c then (n b : ℝ) * Wt W v a b else 0)
        = ∑ b, (n b : ℝ) * Wt W v c b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']; simp
    rw [h1, this, h2]; ring
  have : (pc W v (n + unit c) : ℝ) = pc W v n + Lc W v c n := by linarith
  exact_mod_cast this

theorem pc_zero (v : X) : pc W v 0 = 0 := by simp [pc]

theorem pc_mono (v : X) {n m : X → ℕ} (h : n ≤ m) : pc W v n ≤ pc W v m := by
  unfold pc
  refine Nat.add_le_add (Finset.sum_le_sum fun a _ => ?_) (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun b _ => ?_)
  · exact Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (h a))
  · split_ifs
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (h a) (h b))
    · exact le_rfl

/-- `P_v(n) = 0` iff no two positions of `n` complete `v`. -/
theorem pc_eq_zero_iff (v : X) (n : X → ℕ) :
    pc W v n = 0 ↔ ∀ a b, unit a + unit b ≤ n → ¬ W (unit v + unit a + unit b) := by
  have hnn : ∀ a b, 0 ≤ (descProd n (unit a + unit b) : ℝ) * Wt W v a b :=
    fun a b => mul_nonneg (by positivity) (Wt_nonneg _ _ _)
  have : pc W v n = 0 ↔ ∑ a, ∑ b, (descProd n (unit a + unit b) : ℝ) * Wt W v a b = 0 := by
    rw [← two_pc_descProd]; constructor
    · intro h; simp [h]
    · intro h; exact_mod_cast (show (pc W v n : ℝ) = 0 by linarith)
  rw [this, Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn a b]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro H a b hle hW
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).1 (H a) b (mem_univ _)
    have h2 : (descProd n (unit a + unit b) : ℝ) ≠ 0 := by
      exact_mod_cast (descProd_ne_zero.2 hle)
    have h3 : Wt W v a b = 1 := by simp [Wt, Wi, hW]
    rw [h3, mul_one] at h1
    exact h2 h1
  · intro H a
    refine (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).2 fun b _ => ?_
    by_cases hle : unit a + unit b ≤ n
    · have : Wt W v a b = 0 := by simp [Wt, Wi, H a b hle]
      simp [this]
    · have : descProd n (unit a + unit b) = 0 := descProd_eq_zero hle
      simp [this]

/-! ### Feasibility of an insertion -/

section feas

variable (hdiag : ∀ i, W (Pi.single i (2 + 1)))
include hdiag

/-- For a feasible list `n`, `n + e_a` is feasible iff `P_a(n) = 0`. -/
theorem add_unit_mem_iff {n : X → ℕ} (hn : n ∈ lists 2 W) (a : X) :
    n + unit a ∈ lists 2 W ↔ pc W a n = 0 := by
  rw [pc_eq_zero_iff]
  constructor
  · intro h b c hle hW
    rw [mem_lists hdiag] at h
    refine h (unit a + unit b + unit c) ?_ ?_ hW
    · intro i
      have := hle i
      simp only [Pi.add_apply] at this ⊢
      have : unit a i ≤ unit a i := le_rfl
      omega
    · simp [len_add, len_unit]
  · intro H
    by_contra hf
    obtain ⟨m, hm, hlen, hW⟩ := fail_has_edge hdiag hn hf
    obtain ⟨y, hy⟩ := exists_cnt_eq m hlen
    rw [cnt_two] at hy
    rw [← hy] at hm hW
    refine H (y 0) (y 1) hm ?_
    rw [show unit a + unit (y 0) + unit (y 1) = unit (y 0) + unit (y 1) + unit a by abel]
    exact hW

theorem add_two_mem_iff {n : X → ℕ} (hn : n ∈ lists 2 W) (a b : X) :
    n + unit a + unit b ∈ lists 2 W ↔ pc W a n = 0 ∧ pc W b n = 0 ∧ Lc W a b n = 0 := by
  constructor
  · intro h
    have ha : n + unit a ∈ lists 2 W := lists_down hdiag _ _ h
    have h1 := (add_unit_mem_iff hdiag hn a).1 ha
    have h2 := (add_unit_mem_iff hdiag ha b).1 h
    rw [pc_add_unit] at h2
    have : Lc W b a n = Lc W a b n := by
      unfold Lc; refine Finset.sum_congr rfl fun y _ => ?_; rw [Wn_swap12]
    omega
  · rintro ⟨h1, h2, h3⟩
    have ha : n + unit a ∈ lists 2 W := (add_unit_mem_iff hdiag hn a).2 h1
    refine (add_unit_mem_iff hdiag ha b).2 ?_
    rw [pc_add_unit]
    have : Lc W b a n = Lc W a b n := by
      unfold Lc; refine Finset.sum_congr rfl fun y _ => ?_; rw [Wn_swap12]
    omega

end feas

/-! ### The penalty factor and the partition function -/

theorem one_sub_cl_nonneg (s : ℝ) : 0 ≤ 1 - cl s := by linarith [cl_le_one s]

theorem one_sub_cl_le_one (s : ℝ) : 1 - cl s ≤ 1 := by linarith [cl_nonneg s]

omit [Fintype X] [DecidableEq X] in
theorem list_prod_nonneg {l : List (X × ℝ)} {f : X × ℝ → ℝ} (hf : ∀ e, 0 ≤ f e) :
    0 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.prod_cons]; exact mul_nonneg (hf e) ih

omit [Fintype X] [DecidableEq X] in
theorem list_prod_le_one {l : List (X × ℝ)} {f : X × ℝ → ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (hf1 : ∀ e, f e ≤ 1) : (l.map f).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons]
    calc f e * (l.map f).prod ≤ 1 * 1 :=
          mul_le_mul (hf1 e) ih (list_prod_nonneg hf0) zero_le_one
      _ = 1 := one_mul 1

omit [Fintype X] [DecidableEq X] in
theorem list_prod_le {l : List (X × ℝ)} {f g : X × ℝ → ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (hfg : ∀ e, f e ≤ g e) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hfg e) ih (list_prod_nonneg hf0) ((hf0 e).trans (hfg e))

omit [Fintype X] [DecidableEq X] in
/-- `1 - ∏ yᵢ ≤ ∑ (1 - yᵢ)` for `yᵢ ∈ [0,1]`. -/
theorem one_sub_list_prod_le {l : List (X × ℝ)} {f : X × ℝ → ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (hf1 : ∀ e, f e ≤ 1) : 1 - (l.map f).prod ≤ (l.map fun e => 1 - f e).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h0 := list_prod_nonneg (l := l) hf0
    have h1 := list_prod_le_one (l := l) hf0 hf1
    nlinarith [hf0 e, hf1 e]

omit [Fintype X] [DecidableEq X] in
theorem list_prod_map_mul (l : List (X × ℝ)) (f g : X × ℝ → ℝ) :
    (l.map fun e => f e * g e).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.prod_cons, ih]; ring

theorem Φ_nonneg (ℋ : List (X × ℝ)) (n : X → ℕ) : 0 ≤ Φ W ℋ n :=
  list_prod_nonneg fun _ => pow_nonneg (one_sub_cl_nonneg _) _

theorem Φ_le_one (ℋ : List (X × ℝ)) (n : X → ℕ) : Φ W ℋ n ≤ 1 :=
  list_prod_le_one (fun _ => pow_nonneg (one_sub_cl_nonneg _) _)
    fun _ => pow_le_one₀ (one_sub_cl_nonneg _) (one_sub_cl_le_one _)

theorem Φ_zero (ℋ : List (X × ℝ)) : Φ W ℋ 0 = 1 := by
  unfold Φ; simp [pc_zero]

theorem Φ_append (ℋ ℋ' : List (X × ℝ)) (n : X → ℕ) :
    Φ W (ℋ ++ ℋ') n = Φ W ℋ n * Φ W ℋ' n := by
  unfold Φ; rw [List.map_append, List.prod_append]

theorem Φ_single (v : X) (s : ℝ) (n : X → ℕ) : Φ W [(v, s)] n = (1 - cl s) ^ pc W v n := by
  simp [Φ]

theorem Φ_anti (ℋ : List (X × ℝ)) {n m : X → ℕ} (h : n ≤ m) : Φ W ℋ m ≤ Φ W ℋ n :=
  list_prod_le (fun _ => pow_nonneg (one_sub_cl_nonneg _) _) fun _ =>
    pow_le_pow_of_le_one (one_sub_cl_nonneg _) (one_sub_cl_le_one _) (pc_mono _ h)

variable (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)

include hdiag hx hz in
theorem one_le_Zh (ℋ : List (X × ℝ)) : 1 ≤ Zh W x z ℋ := by
  unfold Zh
  have := Finset.single_le_sum (f := fun n => wt z x n * Φ W ℋ n)
    (fun n _ => mul_nonneg (wt_nonneg hz hx n) (Φ_nonneg ℋ n)) (zero_mem_lists hdiag)
  simpa [wt_zero, Φ_zero] using this

include hdiag hx hz in
theorem Zh_pos (ℋ : List (X × ℝ)) : 0 < Zh W x z ℋ :=
  lt_of_lt_of_le one_pos (one_le_Zh hdiag hx hz ℋ)

include hx hz in
theorem Zh_append_le (ℋ ℋ' : List (X × ℝ)) : Zh W x z (ℋ ++ ℋ') ≤ Zh W x z ℋ := by
  unfold Zh
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hz hx n)
  rw [Φ_append]
  exact mul_le_of_le_one_right (Φ_nonneg _ _) (Φ_le_one _ _)

include hx hz in
theorem Zh_le_nil (ℋ : List (X × ℝ)) : Zh W x z ℋ ≤ Zh W x z [] := by
  simpa using Zh_append_le (W := W) hx hz [] ℋ

theorem Zh_nil : Zh W x z [] = partition (lists 2 W) x z := by
  unfold Zh partition Φ; simp

include hdiag hx hz in
theorem wh_pos (ℋ : List (X × ℝ)) (c : X) : 0 < wh W x z ℋ c :=
  div_pos (Zh_pos hdiag hx hz _) (Zh_pos hdiag hx hz _)

include hdiag hx hz in
theorem wh_le_one (ℋ : List (X × ℝ)) (c : X) : wh W x z ℋ c ≤ 1 :=
  (div_le_one (Zh_pos hdiag hx hz _)).2 (Zh_append_le hx hz _ _)

include hdiag hx hz in
theorem wh_ge (ℋ : List (X × ℝ)) (c : X) : 1 / Zh W x z [] ≤ wh W x z ℋ c := by
  unfold wh
  have h1 := one_le_Zh hdiag hx hz (ℋ ++ [(c, 1)])
  have h2 := Zh_le_nil (W := W) hx hz ℋ
  have h3 := Zh_pos hdiag hx hz ℋ
  have h4 := Zh_pos (W := W) hdiag hx hz []
  rw [div_le_div_iff₀ h4 h3]
  nlinarith

include hdiag in
/-- For the empty history, `w_∅(c)` is the probability that `c` is insertable. -/
theorem Zh_single_one (c : X) :
    Zh W x z [(c, 1)] = ∑ n ∈ lists 2 W, wt z x n * if n + unit c ∈ lists 2 W then 1 else 0 := by
  unfold Zh
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Φ_single, cl_one, sub_self]
  congr 1
  by_cases h : pc W c n = 0
  · simp [h, (add_unit_mem_iff hdiag hn c).2 h]
  · have : n + unit c ∉ lists 2 W := fun h' => h ((add_unit_mem_iff hdiag hn c).1 h')
    simp [this, zero_pow h]

include hdiag in
/-- `w = ∫ w_∅(c) dc`. -/
theorem sum_wh_nil : ∑ c, x c * wh W x z [] c = expect (lists 2 W) x z (ins (lists 2 W) x) := by
  unfold wh expect ins
  simp only [List.nil_append]
  rw [Zh_nil]
  simp_rw [Zh_single_one hdiag, mul_div_assoc', ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### Shifting positions -/

include hdiag hx hz in
/-- Expected counts under every history are at most `z xᵢ`. -/
theorem sum_count_le (ℋ : List (X × ℝ)) (i : X) :
    ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n * (n i : ℝ) ≤ z * x i * Zh W x z ℋ := by
  have hS : ∀ n j, n + unit j ∈ lists 2 W → n ∈ lists 2 W := lists_down hdiag
  have h := insertion_single (lists 2 W) hS z x (fun m _ => Φ W ℋ (m + unit i)) i
  have e : ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n * (n i : ℝ)
      = ∑ n ∈ lists 2 W, wt z x n * ((n i : ℝ) * Φ W ℋ (n - unit i + unit i)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases Nat.eq_zero_or_pos (n i) with h0 | hp
    · simp [h0]
    · rw [sub_unit_add_unit n i hp]; ring
  rw [e, h]
  unfold Zh
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (mul_nonneg hz (hx i))
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg hz hx m)
  split_ifs
  · exact Φ_anti ℋ fun j => Nat.le_add_right _ _
  · exact Φ_nonneg ℋ m

theorem prod_pow_pair (a b : X) : ∏ i, x i ^ (unit a + unit b) i = x a * x b := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  · rw [Fintype.prod_eq_single a]
    · simp [unit]
    · intro i hi; simp [unit, hi]
  · rw [Fintype.prod_eq_single b]
    · simp [unit]
    · intro i hi; simp [unit, hi]

include hdiag hx hz in
/-- Shifting an ordered pair of distinct positions out of the list. -/
theorem sum_descProd_pair (g : (X → ℕ) → ℝ) (a b : X) :
    ∑ n ∈ lists 2 W, wt z x n * ((descProd n (unit a + unit b) : ℝ) * g n)
      = z ^ 2 * (x a * x b) * ∑ m ∈ lists 2 W, wt z x m *
          (if m + unit a + unit b ∈ lists 2 W then g (m + unit a + unit b) else 0) := by
  have hS : ∀ n d, n + d ∈ lists 2 W → n ∈ lists 2 W := lists_down_add hdiag
  set d := unit a + unit b with hd
  have h := expect_descProd (x := x) hS z d (fun m => g (m + d))
  have hP := partition_pos (lists 2 W) x hz hx (zero_mem_lists hdiag)
  have hlen : len d = 2 := by rw [hd, len_add, len_unit, len_unit]
  rw [hlen, hd, prod_pow_pair] at h
  unfold expect at h
  rw [← hd] at h
  have e1 : ∑ n ∈ lists 2 W, wt z x n * ((descProd n d : ℝ) * g (n - d + d))
      = ∑ n ∈ lists 2 W, wt z x n * ((descProd n d : ℝ) * g n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hle : d ≤ n
    · have : n - d + d = n := by
        funext i; have h' : d i ≤ n i := hle i; simp only [Pi.add_apply, Pi.sub_apply]; omega
      rw [this]
    · simp [descProd_eq_zero hle]
  rw [e1] at h
  have e2 : ∀ m : X → ℕ, m + unit a + unit b = m + d := fun m => by rw [hd, add_assoc]
  simp_rw [e2]
  rw [div_eq_iff hP.ne'] at h
  rw [h]
  field_simp

end

end Papers.turan_poisson_insertion.S8
