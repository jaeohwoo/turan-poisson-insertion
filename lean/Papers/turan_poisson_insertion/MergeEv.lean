/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.MergeBridge

/-!
# The event of the paragraph "The term `F'`" (proof of Corollary 6.2)

For an edge `(a, b, r)`, the event `S6.Ev W a b r` requires that no two positions complete
`a`, `b` or `r`, that no position completes `ab`, and that at most one position has a label in
the completion sets of `ar` or `br` outside that of `ab`. We prove the lower bound used in the
proof of Corollary 6.2 (`ev_bound`):

`P(Ev) ≥ exp(-3t²/2 - tσ) (1 + t(k(a,r) + k(b,r)))`

under the Gibbs law `μ_t`, from Lemma 5.1 (Harris's inequality and conditioning) and Lemma 5.2
(void probabilities), as in the paper. The new ingredient is the bound for the last
requirement: under the (truncated) product Poisson law with means `u`, the probability that the
labels in `J` carry at most one position is at least `(1 + μ) e^{-μ}`, `μ = ∑_J u`
(`le1_ge`), and `(1 + x) e^{-x}` decreases on `x ≥ 0` (`one_add_mul_exp_anti`).
-/

namespace Papers.turan_poisson_insertion.Merge

open Finset Real Papers.turan_poisson_insertion

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Products of indicators and product expectations over a subset -/

omit [Fintype X] [DecidableEq X] in
theorem prod_indR (J : Finset X) (P : X → Prop) :
    ∏ i ∈ J, indR (P i) = indR (∀ i ∈ J, P i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.prod_insert ha, ih, ← indR_and]
    congr 1
    simp [Finset.mem_insert, forall_eq_or_imp]

theorem expect_box_prod_on (B : ℕ) {u : X → ℝ} (hu : ∀ i, 0 ≤ u i) (J : Finset X)
    (f : X → ℕ → ℝ) :
    expect (box B) u 1 (fun n => ∏ i ∈ J, f i (n i))
      = ∏ i ∈ J, ((∑ k ∈ range (B + 1), u i ^ k / (k.factorial : ℝ) * f i k) / S1 B (u i)) := by
  have h := expect_box_prod B u (fun i => if i ∈ J then f i else fun _ => 1)
  have e1 : (fun n : X → ℕ => ∏ i, (if i ∈ J then f i else fun _ => 1) (n i))
      = fun n => ∏ i ∈ J, f i (n i) := by
    funext n
    rw [← Finset.prod_subset (Finset.subset_univ J) (fun i _ hi => by simp [hi])]
    exact Finset.prod_congr rfl fun i hi => by simp [hi]
  rw [e1] at h
  rw [h, ← Finset.prod_subset (Finset.subset_univ J)]
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · intro i _ hi
    simp only [hi, ite_false, mul_one]
    have h1 := one_le_S1 B (hu i)
    unfold S1 at h1 ⊢
    exact div_self (by linarith)

/-! ### At most one position in a set of labels -/

omit [Fintype X] in
theorem le1_pointwise (J : Finset X) (n : X → ℕ) :
    indR (∀ i ∈ J, n i = 0) + ∑ j ∈ J, indR (∀ i ∈ J, n i = if i = j then 1 else 0)
      ≤ indR (∑ j ∈ J, n j ≤ 1) := by
  by_cases h0 : ∀ i ∈ J, n i = 0
  · have hs : ∑ j ∈ J, indR (∀ i ∈ J, n i = if i = j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => indR_of_not fun hc => by
        have := hc j hj
        rw [h0 j hj] at this
        simp at this
    have hle : ∑ j ∈ J, n j ≤ 1 := by rw [Finset.sum_eq_zero h0]; omega
    rw [indR_of h0, hs, indR_of hle]
    norm_num
  · rw [indR_of_not h0, zero_add]
    by_cases hex : ∃ j ∈ J, ∀ i ∈ J, n i = if i = j then 1 else 0
    · obtain ⟨j, hj, hjn⟩ := hex
      have hs : ∑ k ∈ J, indR (∀ i ∈ J, n i = if i = k then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · exact indR_of hjn
        · intro k _ hkj
          refine indR_of_not fun hc => ?_
          have h1 := hc j hj
          have h2 := hjn j hj
          simp only [Ne.symm hkj, ite_false] at h1
          simp only [ite_true] at h2
          omega
        · intro hj'; exact absurd hj hj'
      have hsum : ∑ i ∈ J, n i = 1 := by
        rw [Finset.sum_congr rfl hjn]
        simp [hj]
      rw [hs, indR_of (by omega)]
    · push Not at hex
      have hs : ∑ k ∈ J, indR (∀ i ∈ J, n i = if i = k then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => indR_of_not fun hc => by
          obtain ⟨i, hi, hne⟩ := hex j hj
          exact hne (hc i hi)
      rw [hs]
      exact indR_nonneg _

/-- Under the truncated product Poisson law with means `u`, the labels of `J` carry at most one
position with probability at least `(1 + μ) e^{-μ}`, `μ = ∑_J u`. -/
theorem le1_ge {u : X → ℝ} (hu : ∀ i, 0 ≤ u i) (J : Finset X) :
    (1 + ∑ j ∈ J, u j) * exp (-∑ j ∈ J, u j)
      ≤ expect (box 2) u 1 (fun n => indR (∑ j ∈ J, n j ≤ 1)) := by
  set P0 := ∏ i ∈ J, (S1 2 (u i))⁻¹ with hP0
  have hS1 : ∀ i, 0 < S1 2 (u i) := fun i => lt_of_lt_of_le one_pos (one_le_S1 2 (hu i))
  have hE0 : expect (box 2) u 1 (fun n => indR (∀ i ∈ J, n i = 0)) = P0 := by
    rw [show (fun n : X → ℕ => indR (∀ i ∈ J, n i = 0))
        = fun n => ∏ i ∈ J, indR (n i = 0) from funext fun n => (prod_indR J _).symm,
      expect_box_prod_on 2 hu J (fun _ k => indR (k = 0))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [indR]
  have hEj : ∀ j ∈ J, expect (box 2) u 1
      (fun n => indR (∀ i ∈ J, n i = if i = j then 1 else 0)) = u j * P0 := by
    intro j hj
    rw [show (fun n : X → ℕ => indR (∀ i ∈ J, n i = if i = j then 1 else 0))
        = fun n => ∏ i ∈ J, indR (n i = if i = j then 1 else 0) from
          funext fun n => (prod_indR J _).symm,
      expect_box_prod_on 2 hu J (fun i k => indR (k = if i = j then 1 else 0))]
    have e : ∀ i ∈ J, (∑ k ∈ range (2 + 1), u i ^ k / (k.factorial : ℝ)
          * indR (k = if i = j then 1 else 0)) / S1 2 (u i)
        = (if i = j then u j else 1) * (S1 2 (u i))⁻¹ := by
      intro i _
      by_cases hij : i = j
      · subst hij; simp [indR, div_eq_mul_inv]
      · simp [indR, hij, div_eq_mul_inv]
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, hP0]
    congr 1
    simp [Finset.prod_ite_eq', hj]
  have hZ := partition_box_pos 2 hu
  have hmono := expect_mono zero_le_one hu hZ (fun n _ => le1_pointwise J n)
  rw [expect_add, expect_sum, hE0, Finset.sum_congr rfl hEj, ← Finset.sum_mul] at hmono
  have hP : exp (-∑ j ∈ J, u j) ≤ P0 := by
    rw [← Finset.sum_neg_distrib, exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => ?_
    rw [exp_neg]
    exact inv_anti₀ (hS1 i) (S1_le_exp 2 (hu i))
  have hs0 : 0 ≤ 1 + ∑ j ∈ J, u j := by
    have := Finset.sum_nonneg fun j (_ : j ∈ J) => hu j
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hP hs0]

/-- `(1 + x) e^{-x}` is nonincreasing on `x ≥ 0`. -/
theorem one_add_mul_exp_anti {μ y : ℝ} (hμ : 0 ≤ μ) (hμy : μ ≤ y) :
    (1 + y) * exp (-y) ≤ (1 + μ) * exp (-μ) := by
  have h1 : exp (-μ) = exp (-y) * exp (y - μ) := by rw [← exp_add]; ring_nf
  have h2 := add_one_le_exp (y - μ)
  have hy := (exp_pos (-y)).le
  rw [h1]
  have h3 : (1 + y) ≤ (1 + μ) * (y - μ + 1) := by nlinarith
  have h4 : (1 + μ) * (y - μ + 1) ≤ (1 + μ) * exp (y - μ) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

/-! ### The lower bound for the event -/

variable {W : (X → ℕ) → Prop} {x : X → ℝ}

theorem indR_eq_ind (p : Prop) : indR p = S6.ind p := by
  by_cases hp : p
  · rw [indR_of hp, S6.ind_of hp]
  · rw [indR_of_not hp, S6.ind_of_not hp]

/-- The five decreasing events imply the event of the paragraph "The term `F'`". -/
theorem ev_of_five (a b r : X) (n : X → ℕ) (h1 : NoPair (Cmp3 W a) n)
    (h2 : NoPair (Cmp3 W b) n) (h3 : NoPair (Cmp3 W r) n) (h4 : NoneIn (Jp W a b) n)
    (h5 : ∑ j ∈ S6.Jset W a b r, n j ≤ 1) : S6.Ev W a b r n := by
  refine ⟨?_, ?_, h5⟩
  · intro c hc m hm hl hW
    obtain ⟨j, l, rfl⟩ := len_two_eq hl
    have hP : NoPair (Cmp3 W c) n := by
      rcases hc with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    exact hP j l hW hm
  · intro y hy hW
    have hmem : y ∈ Jp W a b := by
      classical
      unfold Jp
      simpa [S6.tri] using hW
    have := h4 y hmem
    omega

theorem sum_Jset_le (hx0 : ∀ i, 0 ≤ x i) (a b r : X) :
    ∑ j ∈ S6.Jset W a b r, x j ≤ Kp W x a r + Kp W x b r := by
  classical
  have hsub : S6.Jset W a b r ⊆ Jp W a r ∪ Jp W b r := by
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2.1
    rcases hy' with hy' | hy'
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'⟩)
  calc ∑ j ∈ S6.Jset W a b r, x j ≤ ∑ j ∈ Jp W a r ∪ Jp W b r, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hx0 i
    _ ≤ ∑ j ∈ Jp W a r, x j + ∑ j ∈ Jp W b r, x j := by
        rw [← Finset.sum_union_inter]
        have := Finset.sum_nonneg fun j (_ : j ∈ Jp W a r ∩ Jp W b r) => hx0 j
        linarith
    _ = Kp W x a r + Kp W x b r := by rw [sum_Jp, sum_Jp]

/-- **The event of the term `F'`** (proof of Corollary 6.2): under `μ_t`,
`P(Ev) ≥ exp(-3t²/2 - tσ) (1 + t(k(a,r) + k(b,r)))`. -/
theorem ev_bound (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hreg : Regular 2 W x) {h t : ℝ} (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) (ht : 0 < t)
    (a b r : X) :
    Real.exp (-(3 * t ^ 2 / 2) - t * S6.sig W x h a b r)
        * (1 + t * (S6.kk W x h a r + S6.kk W x h b r))
      ≤ expect (lists 2 W) x (t / h) (fun n => S6.ind (S6.Ev W a b r n)) := by
  classical
  set z := t / h with hzdef
  have hz : 0 < z := div_pos ht hh
  have hzt : z * h = t := by rw [hzdef]; field_simp
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set u : X → ℝ := fun i => z * x i with hudef
  have hu0 : ∀ i, 0 ≤ u i := fun i => mul_nonneg hz.le (hx0 i)
  have huz : ∀ i, u i ≤ z * x i := fun i => le_rfl
  set J := S6.Jset W a b r with hJ
  set F : Fin 5 → (X → ℕ) → ℝ := ![fun n => indR (NoPair (Cmp3 W a) n),
    fun n => indR (NoPair (Cmp3 W b) n), fun n => indR (NoPair (Cmp3 W r) n),
    fun n => indR (NoneIn (Jp W a b) n), fun n => indR (∑ j ∈ J, n j ≤ 1)] with hF
  have hle1d : ∀ n m : X → ℕ, (∑ j ∈ J, m j ≤ 1) → n ≤ m → ∑ j ∈ J, n j ≤ 1 :=
    fun n m hm hnm => le_trans (Finset.sum_le_sum fun j _ => hnm j) hm
  have hFd : ∀ k ∈ (univ : Finset (Fin 5)), Decr (box 2) (F k) := by
    intro k _
    fin_cases k
    · exact decr_ind (noPair_decr _)
    · exact decr_ind (noPair_decr _)
    · exact decr_ind (noPair_decr _)
    · exact decr_ind (noneIn_decr _)
    · exact decr_ind hle1d
  have hF0 : ∀ k ∈ (univ : Finset (Fin 5)), ∀ n ∈ box 2, 0 ≤ F k n := by
    intro k _ n _
    fin_cases k <;> exact indR_nonneg _
  have hH := harris_prod univ 2 hu0 F hFd hF0
  have hC := harris_cond 2 hu0 lists_subset_box (fun n m hm hnm => lists_le hdiag hm hnm)
    (zero_mem_lists hdiag) (decr_prod univ F hFd hF0)
  have hZ : 0 < partition (lists 2 W) u 1 :=
    partition_pos _ _ zero_le_one hu0 (zero_mem_lists hdiag)
  have hpt : ∀ n ∈ lists 2 W, (fun n => ∏ k ∈ (univ : Finset (Fin 5)), F k n) n
      ≤ S6.ind (S6.Ev W a b r n) := by
    intro n _
    simp only [Fin.prod_univ_five, hF, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← indR_and, ← indR_and, ← indR_and, ← indR_and, indR_eq_ind]
    by_cases hA : (((NoPair (Cmp3 W a) n ∧ NoPair (Cmp3 W b) n) ∧ NoPair (Cmp3 W r) n) ∧
        NoneIn (Jp W a b) n) ∧ ∑ j ∈ J, n j ≤ 1
    · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hA
      rw [S6.ind_of (ev_of_five a b r n h1 h2 h3 h4 h5), ← indR_eq_ind]
      exact indR_le_one _
    · rw [← indR_eq_ind, indR_of_not hA]
      exact S6.ind_nonneg _
  have hM := expect_mono zero_le_one hu0 hZ hpt
  rw [expect_scale]
  refine le_trans ?_ (hC.trans hM)
  refine le_trans ?_ hH
  rw [Fin.prod_univ_five]
  simp only [hF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  -- the five lower bounds
  have hv : ∀ c, exp (-(t ^ 2 / 2))
      ≤ expect (box 2) u 1 (fun n => indR (NoPair (Cmp3 W c) n)) := by
    intro c
    have := void_one_product hreg hhp hu0 huz c (by norm_num : 1 ≤ 2)
    rw [hzt] at this
    exact this.1.trans this.2
  have hn : exp (-(t * kn W x h a b))
      ≤ expect (box 2) u 1 (fun n => indR (NoneIn (Jp W a b) n)) := by
    have := noneIn_ge 2 hu0 (Jp W a b)
    have e : ∑ j ∈ Jp W a b, u j = t * kn W x h a b := by
      rw [hudef, ← Finset.mul_sum, sum_Jp, ← hzt]
      unfold kn
      field_simp
    rw [e] at this
    exact this
  set y := t * (kn W x h a r + kn W x h b r) with hy
  have hμ0 : 0 ≤ ∑ j ∈ J, u j := Finset.sum_nonneg fun j _ => hu0 j
  have hμy : ∑ j ∈ J, u j ≤ y := by
    rw [hudef, ← Finset.mul_sum, hy, ← hzt]
    have := sum_Jset_le (W := W) hx0 a b r
    unfold kn
    rw [show z * h * (Kp W x a r / h + Kp W x b r / h) = z * (Kp W x a r + Kp W x b r) by
      field_simp]
    exact mul_le_mul_of_nonneg_left this hz.le
  have hl : (1 + y) * exp (-y) ≤ expect (box 2) u 1 (fun n => indR (∑ j ∈ J, n j ≤ 1)) :=
    (one_add_mul_exp_anti hμ0 hμy).trans (le1_ge hu0 J)
  have e : Real.exp (-(3 * t ^ 2 / 2) - t * S6.sig W x h a b r)
        * (1 + t * (S6.kk W x h a r + S6.kk W x h b r))
      = exp (-(t ^ 2 / 2)) * exp (-(t ^ 2 / 2)) * exp (-(t ^ 2 / 2))
        * exp (-(t * kn W x h a b)) * ((1 + y) * exp (-y)) := by
    rw [hy]
    unfold S6.sig
    rw [kk_eq_kn, kk_eq_kn, kk_eq_kn]
    rw [show -(3 * t ^ 2 / 2) - t * (kn W x h a b + kn W x h a r + kn W x h b r)
        = -(t ^ 2 / 2) + -(t ^ 2 / 2) + -(t ^ 2 / 2) + -(t * kn W x h a b)
          + -(t * (kn W x h a r + kn W x h b r)) by ring]
    simp only [Real.exp_add]
    ring
  rw [e]
  have p1 := (exp_pos (-(t ^ 2 / 2))).le
  have p2 := (exp_pos (-(t * kn W x h a b))).le
  have p3 : 0 ≤ (1 + y) * exp (-y) := by
    have : 0 ≤ y := by
      rw [hy]
      exact mul_nonneg ht.le (add_nonneg (kn_nonneg hx0 hh a r) (kn_nonneg hx0 hh b r))
    positivity
  have hEn : ∀ F : (X → ℕ) → ℝ, (∀ n, 0 ≤ F n) → 0 ≤ expect (box 2) u 1 F :=
    fun F hF0 => expect_nonneg zero_le_one hu0 (partition_box_pos 2 hu0) fun n _ => hF0 n
  have q1 := hEn _ fun n => indR_nonneg (NoPair (Cmp3 W a) n)
  have q2 := hEn _ fun n => indR_nonneg (NoPair (Cmp3 W b) n)
  have q3 := hEn _ fun n => indR_nonneg (NoPair (Cmp3 W r) n)
  have q4 := hEn _ fun n => indR_nonneg (NoneIn (Jp W a b) n)
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (hv a) (hv b) p1 q1) (hv r) p1
    (mul_nonneg q1 q2)) hn p2 (mul_nonneg (mul_nonneg q1 q2) q3)) hl p3
    (mul_nonneg (mul_nonneg (mul_nonneg q1 q2) q3) q4)

end

end Papers.turan_poisson_insertion.Merge
