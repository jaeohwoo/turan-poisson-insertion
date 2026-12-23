/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Harris

/-!
# Void probabilities under product Poisson laws (Lemma 5.2, product-law part)

For a finite index set `I`, means `u ≥ 0` and a box `{0, …, B}^I` with `B ≥ 1`, this file
proves the two lower bounds of Lemma 5.2 for the (truncated) product Poisson law:

* `noPair_ge`: for a symmetric relation `P` ("the labels `j, l` complete the fixed object"),
  the probability that no two distinct positions carry labels `j, l` with `P j l` is at least
  `exp(-½ ∑_{j,l} P(j,l) u_j u_l)`;
* `noneIn_ge`: the probability that no position has label in `J` is at least `exp(-∑_J u)`.

Both events are decreasing (`noPair_decr`, `noneIn_decr`), so by `harris_prod` and
`harris_cond` products of these bounds are lower bounds for intersections, both under the
product law and under any decreasing conditioning.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

/-! ### Scalar inequalities -/

/-- `1 - (1 - e^{-a})(1 - e^{-b}) ≥ e^{-ab}` for `a, b ≥ 0`. -/
theorem one_sub_mul_exp_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp (-(a * b)) ≤ 1 - (1 - exp (-a)) * (1 - exp (-b)) := by
  set q := exp (-b)
  have hq0 : 0 < q := exp_pos _
  have hq1 : q ≤ 1 := by rw [exp_le_one_iff]; linarith
  have hqb : 1 - q ≤ b := by have := add_one_le_exp (-b); linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ 0) (by linarith : 0 ≤ 1 - q)
    hq0.le (by ring : (1 - q) + q = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hconv
  have h1 : exp (-(a * b)) ≤ exp ((1 - q) * -a) := by
    rw [exp_le_exp]; nlinarith
  nlinarith [h1, hconv]

/-- `(1 + u) e^{-u} ≥ e^{-u²/2}` for `u ≥ 0`. -/
theorem exp_neg_sq_le {u : ℝ} (hu : 0 ≤ u) : exp (-(u ^ 2 / 2)) ≤ (1 + u) * exp (-u) := by
  let φ : ℝ → ℝ := fun y => (1 + y) * exp (y ^ 2 / 2 - y)
  have hd : ∀ y, HasDerivAt φ (y ^ 2 * exp (y ^ 2 / 2 - y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y) (y - 1) y := by
      have := ((hasDerivAt_pow 2 y).div_const 2).sub (hasDerivAt_id y)
      exact this.congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
    have hc : HasDerivAt (fun y : ℝ => 1 + y) 1 y := by
      simpa using (hasDerivAt_id y).const_add 1
    exact (hc.mul h1.exp).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) fun y _ => by positivity
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  simp only [φ] at h
  norm_num at h
  have e : exp (u ^ 2 / 2 - u) = exp (-u) / exp (-(u ^ 2 / 2)) := by
    rw [← exp_sub]; ring_nf
  rw [e, mul_div_assoc', le_div_iff₀ (exp_pos _), one_mul] at h
  exact h

/-! ### The two void events -/

section events

variable {I : Type*} [DecidableEq I]

/-- No two distinct positions carry labels `j, l` with `P j l`. -/
@[expose] def NoPair (P : I → I → Prop) (n : I → ℕ) : Prop :=
  ∀ j l, P j l → ¬ unit j + unit l ≤ n

/-- No position has a label in `J`. -/
@[expose] def NoneIn (J : Finset I) (n : I → ℕ) : Prop := ∀ j ∈ J, n j = 0

open Classical in
/-- The real indicator of a predicate. -/
@[expose] noncomputable def indR (A : Prop) : ℝ := if A then 1 else 0

theorem indR_nonneg (A : Prop) : 0 ≤ indR A := by unfold indR; split_ifs <;> norm_num

theorem indR_le_one (A : Prop) : indR A ≤ 1 := by unfold indR; split_ifs <;> norm_num

theorem indR_of {A : Prop} (h : A) : indR A = 1 := by simp [indR, h]

theorem indR_of_not {A : Prop} (h : ¬ A) : indR A = 0 := by simp [indR, h]

@[simp] theorem indR_true : indR True = 1 := indR_of trivial

@[simp] theorem indR_false : indR False = 0 := indR_of_not id

theorem indR_and (A C : Prop) : indR (A ∧ C) = indR A * indR C := by
  by_cases hA : A <;> by_cases hC : C <;> simp [indR, hA, hC]

theorem indR_mono {A C : Prop} (h : A → C) : indR A ≤ indR C := by
  by_cases hA : A
  · rw [indR_of hA, indR_of (h hA)]
  · rw [indR_of_not hA]; exact indR_nonneg _

omit [DecidableEq I] in
theorem decr_ind {s : Finset (I → ℕ)} {A : (I → ℕ) → Prop} (hA : ∀ n m, A m → n ≤ m → A n) :
    Decr s (fun n => indR (A n)) := fun n _ m _ hnm => indR_mono fun h => hA n m h hnm

theorem noPair_decr (P : I → I → Prop) : ∀ n m, NoPair P m → n ≤ m → NoPair P n :=
  fun _ _ hm hnm j l hP hle => hm j l hP (hle.trans hnm)

omit [DecidableEq I] in
theorem noneIn_decr (J : Finset I) : ∀ n m, NoneIn J m → n ≤ m → NoneIn J n :=
  fun _ _ hm hnm j hj => Nat.eq_zero_of_le_zero ((hnm j).trans (hm j hj).le)

theorem unit_apply_self (j : I) : unit j j = 1 := by simp [unit]

theorem unit_apply_ne {j i : I} (h : i ≠ j) : unit j i = 0 := by simp [unit, h]

theorem unit_add_unit_le_iff_ne {j l : I} (h : j ≠ l) (n : I → ℕ) :
    unit j + unit l ≤ n ↔ 1 ≤ n j ∧ 1 ≤ n l := by
  constructor
  · intro hle
    have h1 := hle j
    have h2 := hle l
    simp only [Pi.add_apply, unit_apply_self, unit_apply_ne h, unit_apply_ne (Ne.symm h)] at h1 h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩ i
    simp only [Pi.add_apply]
    by_cases hi : i = j
    · subst hi
      rw [unit_apply_self, unit_apply_ne h]; omega
    · by_cases hi' : i = l
      · subst hi'
        rw [unit_apply_self, unit_apply_ne hi]; omega
      · rw [unit_apply_ne hi, unit_apply_ne hi']; omega

theorem unit_add_unit_le_iff_eq (j : I) (n : I → ℕ) : unit j + unit j ≤ n ↔ 2 ≤ n j := by
  constructor
  · intro hle
    have := hle j
    simp only [Pi.add_apply, unit_apply_self] at this
    omega
  · intro h i
    simp only [Pi.add_apply]
    by_cases hi : i = j
    · subst hi; rw [unit_apply_self]; omega
    · rw [unit_apply_ne hi]; omega

end events

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The truncated exponential series `∑_{k ≤ B} a^k / k!`. -/
@[expose] noncomputable def S1 (B : ℕ) (a : ℝ) : ℝ := ∑ k ∈ range (B + 1), a ^ k / (k.factorial : ℝ)

theorem one_le_S1 (B : ℕ) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ S1 B a := by
  unfold S1
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ k ∈ range B, a ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

theorem S1_le_exp (B : ℕ) {a : ℝ} (ha : 0 ≤ a) : S1 B a ≤ exp a := sum_le_exp_of_nonneg ha _

theorem S1_ge_one_add {B : ℕ} (hB : 1 ≤ B) {a : ℝ} (ha : 0 ≤ a) : 1 + a ≤ S1 B a := by
  unfold S1
  obtain ⟨C, rfl⟩ : ∃ C, B = C + 1 := ⟨B - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have : 0 ≤ ∑ k ∈ range C, a ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    Nat.factorial_one]
  linarith

/-! ### Product-form expectations -/

theorem expect_box_prod (B : ℕ) (u : I → ℝ) (f : I → ℕ → ℝ) :
    expect (box B) u 1 (fun n => ∏ i, f i (n i))
      = ∏ i, ((∑ k ∈ range (B + 1), u i ^ k / (k.factorial : ℝ) * f i k) / S1 B (u i)) := by
  unfold expect partition
  rw [Finset.prod_div_distrib]
  congr 1
  · simp only [wt_one_eq_pw, pw, ← Finset.prod_mul_distrib]
    unfold box
    exact (Finset.prod_univ_sum (fun _ : I => range (B + 1))
      (fun i k => u i ^ k / (k.factorial : ℝ) * f i k)).symm
  · simp only [wt_one_eq_pw, pw, S1]
    unfold box
    exact (Finset.prod_univ_sum (fun _ : I => range (B + 1))
      (fun i k => u i ^ k / (k.factorial : ℝ))).symm

theorem expect_box_one (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (j : I) (g : ℕ → ℝ) :
    expect (box B) u 1 (fun n => g (n j))
      = (∑ k ∈ range (B + 1), u j ^ k / (k.factorial : ℝ) * g k) / S1 B (u j) := by
  have h := expect_box_prod B u (fun i => if i = j then g else fun _ => 1)
  have e1 : (fun n : I → ℕ => ∏ i, (if i = j then g else fun _ => 1) (n i))
      = fun n => g (n j) := by
    funext n
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [e1] at h
  rw [h, Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp only [hi, ite_false, mul_one]
    have h1 := one_le_S1 B (hu i)
    unfold S1 at h1 ⊢
    exact div_self (by linarith)
  · simp

theorem expect_box_two (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {j l : I} (hjl : j ≠ l)
    (g g' : ℕ → ℝ) :
    expect (box B) u 1 (fun n => g (n j) * g' (n l))
      = expect (box B) u 1 (fun n => g (n j)) * expect (box B) u 1 (fun n => g' (n l)) := by
  rw [expect_box_one B hu j, expect_box_one B hu l]
  have h := expect_box_prod B u
    (fun i => if i = j then g else if i = l then g' else fun _ => 1)
  have e1 : (fun n : I → ℕ => ∏ i, (if i = j then g else if i = l then g' else fun _ => 1) (n i))
      = fun n => g (n j) * g' (n l) := by
    funext n
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hjl, Finset.mem_univ l⟩)]
    rw [Finset.prod_eq_one]
    · simp [Ne.symm hjl]
    · intro i hi
      simp only [Finset.mem_erase] at hi
      simp [hi.1, hi.2.1]
  rw [e1] at h
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hjl, Finset.mem_univ l⟩)]
  rw [Finset.prod_eq_one]
  · simp [Ne.symm hjl]
  · intro i hi
    simp only [Finset.mem_erase] at hi
    simp only [hi.1, hi.2.1, ite_false, mul_one]
    have h1 := one_le_S1 B (hu i)
    unfold S1 at h1 ⊢
    exact div_self (by linarith)

theorem expect_box_zero (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (j : I) :
    exp (-u j) ≤ expect (box B) u 1 (fun n => indR (n j = 0)) := by
  rw [expect_box_one B hu j (fun k => indR (k = 0))]
  rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [indR, hk]) (by simp)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, indR_true,
    mul_one]
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by linarith [one_le_S1 B (hu j)]) (S1_le_exp B (hu j))

theorem expect_box_le_one {B : ℕ} (hB : 1 ≤ B) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (j : I) :
    exp (-(u j ^ 2 / 2)) ≤ expect (box B) u 1 (fun n => indR (n j ≤ 1)) := by
  rw [expect_box_one B hu j (fun k => indR (k ≤ 1))]
  have e : ∑ k ∈ range (B + 1), u j ^ k / (k.factorial : ℝ) * indR (k ≤ 1) = 1 + u j := by
    obtain ⟨C, rfl⟩ : ∃ C, B = C + 1 := ⟨B - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp only [indR_of (show 0 + 1 ≤ 1 by omega), indR_of (show 0 ≤ 1 by omega)]
      simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one, pow_zero,
        Nat.factorial_zero]
      ring
    · intro k _
      rw [indR_of_not (by omega), mul_zero]
  rw [e]
  have hS := S1_le_exp B (hu j)
  have hS1 := one_le_S1 B (hu j)
  calc exp (-(u j ^ 2 / 2)) ≤ (1 + u j) * exp (-u j) := exp_neg_sq_le (hu j)
    _ = (1 + u j) / exp (u j) := by rw [exp_neg, div_eq_mul_inv]
    _ ≤ (1 + u j) / S1 B (u j) :=
        div_le_div_of_nonneg_left (by linarith [hu j]) (by linarith) hS

theorem noneIn_ge (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (J : Finset I) :
    exp (-∑ j ∈ J, u j) ≤ expect (box B) u 1 (fun n => indR (NoneIn J n)) := by
  have hprod : (fun n => indR (NoneIn J n)) = fun n => ∏ j ∈ J, indR (n j = 0) := by
    funext n
    induction J using Finset.induction_on with
    | empty => simp [NoneIn, indR]
    | @insert a J ha ih =>
      rw [Finset.prod_insert ha, ← ih]
      unfold NoneIn
      rw [← indR_and]
      congr 1
      simp [Finset.mem_insert, forall_eq_or_imp]
  rw [hprod]
  calc exp (-∑ j ∈ J, u j) = ∏ j ∈ J, exp (-u j) := by
        rw [← Finset.sum_neg_distrib, exp_sum]
    _ ≤ ∏ j ∈ J, expect (box B) u 1 (fun n => indR (n j = 0)) := by
        refine Finset.prod_le_prod₀ (fun j _ => (exp_pos _).le) fun j _ => ?_
        have := expect_box_zero B hu j
        simpa [indR] using this
    _ ≤ _ := harris_prod J B hu _ (fun j _ => decr_ind fun n m hm hnm =>
          Nat.eq_zero_of_le_zero ((hnm j).trans hm.le)) (fun j _ n _ => indR_nonneg _)

/-- The pair events: `j, l` are not both present (twice present if `j = l`). -/
theorem pair_ge {B : ℕ} (hB : 1 ≤ B) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (j l : I) :
    exp (-(if j = l then u j ^ 2 / 2 else u j * u l))
      ≤ expect (box B) u 1 (fun n => indR (¬ unit j + unit l ≤ n)) := by
  by_cases h : j = l
  · subst h
    simp only [ite_true]
    have e : (fun n : I → ℕ => indR (¬ unit j + unit j ≤ n)) = fun n => indR (n j ≤ 1) := by
      funext n
      rw [unit_add_unit_le_iff_eq]
      congr 1
      apply propext
      omega
    rw [e]
    exact expect_box_le_one hB hu j
  · simp only [h, ite_false]
    have hZ := partition_box_pos B hu
    set g : ℕ → ℝ := fun k => indR (1 ≤ k)
    have e : (fun n : I → ℕ => indR (¬ unit j + unit l ≤ n))
        = fun n => 1 * (fun _ => (1 : ℝ)) n + (-1) * (g (n j) * g (n l))
            + 0 * (fun _ => (1 : ℝ)) n := by
      funext n
      rw [unit_add_unit_le_iff_ne h]
      by_cases h1 : 1 ≤ n j <;> by_cases h2 : 1 ≤ n l <;> simp [g, indR, h1, h2]
    rw [e, expect_comb, expect_const 1 hZ.ne', expect_box_two B hu h g g]
    have hp : ∀ i, expect (box B) u 1 (fun n => g (n i))
        = 1 - expect (box B) u 1 (fun n => indR (n i = 0)) := by
      intro i
      have e2 : (fun n : I → ℕ => g (n i))
          = fun n => 1 * (fun _ => (1 : ℝ)) n + (-1) * indR (n i = 0)
              + 0 * (fun _ => (1 : ℝ)) n := by
        funext n
        by_cases h0 : n i = 0
        · simp [g, indR, h0]
        · have : 1 ≤ n i := Nat.one_le_iff_ne_zero.2 h0
          simp [g, indR, h0, this]
      rw [e2, expect_comb, expect_const 1 hZ.ne']
      ring
    rw [hp j, hp l]
    have hj := expect_box_zero B hu j
    have hl := expect_box_zero B hu l
    have hj1 : expect (box B) u 1 (fun n => indR (n j = 0)) ≤ 1 := by
      calc _ ≤ expect (box B) u 1 (fun _ => 1) :=
            expect_mono zero_le_one hu hZ fun n _ => indR_le_one _
        _ = 1 := expect_const 1 hZ.ne'
    have hl1 : expect (box B) u 1 (fun n => indR (n l = 0)) ≤ 1 := by
      calc _ ≤ expect (box B) u 1 (fun _ => 1) :=
            expect_mono zero_le_one hu hZ fun n _ => indR_le_one _
        _ = 1 := expect_const 1 hZ.ne'
    have key := one_sub_mul_exp_ge (hu j) (hu l)
    have hej : exp (-u j) ≤ 1 := by rw [exp_le_one_iff]; linarith [hu j]
    have hel : exp (-u l) ≤ 1 := by rw [exp_le_one_iff]; linarith [hu l]
    nlinarith [mul_le_mul (by linarith : 1 - expect (box B) u 1 (fun n => indR (n j = 0))
      ≤ 1 - exp (-u j)) (by linarith : 1 - expect (box B) u 1 (fun n => indR (n l = 0))
      ≤ 1 - exp (-u l)) (by linarith) (by linarith)]

/-- **Lemma 5.2(1)**, product-law form: for a symmetric relation `P`, the probability that no
two distinct positions carry labels `j, l` with `P j l` is at least
`exp(-½ ∑_{j,l} P(j,l) u_j u_l)`. -/
theorem noPair_ge {B : ℕ} (hB : 1 ≤ B) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (P : I → I → Prop)
    (hP : ∀ j l, P j l → P l j) :
    exp (-(1 / 2 * ∑ j, ∑ l, indR (P j l) * (u j * u l)))
      ≤ expect (box B) u 1 (fun n => indR (NoPair P n)) := by
  classical
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  set s : Finset (I × I) := (univ ×ˢ univ).filter (fun q => q.1 ≤ q.2 ∧ P q.1 q.2)
  set c : I × I → ℝ := fun q => if q.1 = q.2 then u q.1 ^ 2 / 2 else u q.1 * u q.2
  -- the event is the intersection of the pair events over `s`
  have hprod : (fun n => indR (NoPair P n))
      = fun n => ∏ q ∈ s, indR (¬ unit q.1 + unit q.2 ≤ n) := by
    funext n
    have : NoPair P n ↔ ∀ q ∈ s, ¬ unit q.1 + unit q.2 ≤ n := by
      constructor
      · intro h q hq
        simp only [s, Finset.mem_filter] at hq
        exact h q.1 q.2 hq.2.2
      · intro h j l hjl
        rcases le_total j l with hle | hle
        · exact h (j, l) (by simp [s, hle, hjl])
        · rw [add_comm]
          exact h (l, j) (by simp [s, hle, hP j l hjl])
    rw [show indR (NoPair P n) = indR (∀ q ∈ s, ¬ unit q.1 + unit q.2 ≤ n) by rw [this]]
    clear this
    induction s using Finset.induction_on with
    | empty => simp [indR]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih, ← indR_and]
      congr 1
      simp [Finset.mem_insert, forall_eq_or_imp]
  -- the exponent is the sum of `c` over `s`
  have hsum : 1 / 2 * ∑ j, ∑ l, indR (P j l) * (u j * u l) = ∑ q ∈ s, c q := by
    have e1 : ∑ q ∈ s, c q = ∑ j, ∑ l, indR (j ≤ l ∧ P j l) * c (j, l) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases h : j ≤ l ∧ P j l <;> simp [indR, h]
    have e2 : ∀ j l, indR (P j l) * (u j * u l)
        = indR (j < l ∧ P j l) * (u j * u l) + indR (l < j ∧ P l j) * (u l * u j)
          + indR (j = l ∧ P j l) * (u j * u l) := by
      intro j l
      rcases lt_trichotomy j l with h | h | h
      · simp [indR, h, h.ne, not_lt.2 h.le]
      · subst h; simp [indR]
      · by_cases hjl : P j l
        · simp [indR, h, h.ne', not_lt.2 h.le, hjl, hP j l hjl]; ring
        · have : ¬ P l j := fun h' => hjl (hP l j h')
          simp [indR, h, h.ne', not_lt.2 h.le, hjl, this]
    simp_rw [e2, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j l => indR (l < j ∧ P l j) * (u l * u j)), e1]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy j l with h | h | h
    · simp [indR, c, h, h.le, h.ne]; ring
    · subst h; simp [indR, c]; ring_nf
    · simp [indR, c, h.ne', not_lt.2 h.le, not_le.2 h]
  rw [hprod, hsum, ← Finset.sum_neg_distrib, exp_sum]
  calc ∏ q ∈ s, exp (-c q)
        ≤ ∏ q ∈ s, expect (box B) u 1 (fun n => indR (¬ unit q.1 + unit q.2 ≤ n)) :=
        Finset.prod_le_prod₀ (fun q _ => (exp_pos _).le) fun q _ => pair_ge hB hu q.1 q.2
    _ ≤ _ := harris_prod s B hu _ (fun q _ => decr_ind fun n m hm hnm h => hm (h.trans hnm))
          (fun q _ n _ => indR_nonneg _)

end

end Papers.turan_poisson_insertion
