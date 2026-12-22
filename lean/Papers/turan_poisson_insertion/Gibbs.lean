/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Insertion

/-!
# The Gibbs list and its moments (Section 3 of the manuscript)

For a finite set `S` of count vectors (the feasible lists) the Gibbs list at activity `z`
has law `μ_z(n) ∝ 1_S(n) wt z x n`. This file proves:

* the derivative rule `z d/dz E_z f = Cov(N, f)`, which is the statement
  "differentiation with respect to `log z` gives the covariance with `N`";
* the normalized insertion identity (Lemma 3.1);
* `E N = z w`, `Var N = z (w + Cov(N,U))`, and
  `E P_del = z Var U - Cov(N,U)` with `P_del` the expected number of repairs;
* positivity: `Var N > 0`, `0 < w ≤ 1`.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X]

/-- The length `N` of a list. -/
@[expose] def len (n : X → ℕ) : ℕ := ∑ i, n i

/-- The `z`-free part of the weight. -/
@[expose] noncomputable def coef (x : X → ℝ) (n : X → ℕ) : ℝ :=
  ∏ j, x j ^ n j / ((n j).factorial : ℝ)

theorem wt_eq (z : ℝ) (x : X → ℝ) (n : X → ℕ) : wt z x n = z ^ len n * coef x n := by
  unfold wt coef len
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_pow]; ring

theorem wt_nonneg {z : ℝ} {x : X → ℝ} (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i) (n : X → ℕ) :
    0 ≤ wt z x n := by
  unfold wt
  exact Finset.prod_nonneg fun j _ => div_nonneg (pow_nonneg (mul_nonneg hz (hx j)) _)
    (by positivity)

theorem wt_zero (z : ℝ) (x : X → ℝ) : wt z x (0 : X → ℕ) = 1 := by simp [wt]

theorem len_add (a b : X → ℕ) : len (a + b) = len a + len b := by
  simp [len, Finset.sum_add_distrib]

variable (S : Finset (X → ℕ)) (x : X → ℝ)

/-- The partition function. -/
@[expose] noncomputable def partition (z : ℝ) : ℝ := ∑ n ∈ S, wt z x n

/-- Expectation under the Gibbs list `μ_z`. -/
@[expose] noncomputable def expect (z : ℝ) (f : (X → ℕ) → ℝ) : ℝ :=
  (∑ n ∈ S, wt z x n * f n) / partition S x z

/-- Covariance under `μ_z`. -/
@[expose] noncomputable def cov (z : ℝ) (f g : (X → ℕ) → ℝ) : ℝ :=
  expect S x z (fun n => f n * g n) - expect S x z f * expect S x z g

/-- Variance under `μ_z`. -/
@[expose] noncomputable def var (z : ℝ) (f : (X → ℕ) → ℝ) : ℝ := cov S x z f f

/-- The length as a real function. -/
@[expose] noncomputable def lenR (n : X → ℕ) : ℝ := (len n : ℝ)

/-! ### Linearity -/

section linear

variable {S x} {z : ℝ}

theorem expect_congr {f g : (X → ℕ) → ℝ} (h : ∀ n ∈ S, f n = g n) :
    expect S x z f = expect S x z g := by
  unfold expect
  rw [Finset.sum_congr rfl fun n hn => by rw [h n hn]]

theorem expect_add (f g : (X → ℕ) → ℝ) :
    expect S x z (fun n => f n + g n) = expect S x z f + expect S x z g := by
  unfold expect
  rw [← add_div, ← Finset.sum_add_distrib]
  simp only [mul_add]

theorem expect_mul_left (c : ℝ) (f : (X → ℕ) → ℝ) :
    expect S x z (fun n => c * f n) = c * expect S x z f := by
  unfold expect
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem expect_const (c : ℝ) (hZ : partition S x z ≠ 0) :
    expect S x z (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul]
  change partition S x z * c / partition S x z = c
  field_simp

theorem expect_comb (a b c : ℝ) (f g h : (X → ℕ) → ℝ) :
    expect S x z (fun n => a * f n + b * g n + c * h n)
      = a * expect S x z f + b * expect S x z g + c * expect S x z h := by
  rw [expect_add (fun n => a * f n + b * g n) (fun n => c * h n), expect_add,
    expect_mul_left, expect_mul_left, expect_mul_left]

theorem expect_mono (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i) (hZ : 0 < partition S x z)
    {f g : (X → ℕ) → ℝ} (h : ∀ n ∈ S, f n ≤ g n) : expect S x z f ≤ expect S x z g := by
  unfold expect
  refine div_le_div_of_nonneg_right ?_ hZ.le
  exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (wt_nonneg hz hx n)

theorem expect_nonneg (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i) (hZ : 0 < partition S x z)
    {f : (X → ℕ) → ℝ} (h : ∀ n ∈ S, 0 ≤ f n) : 0 ≤ expect S x z f := by
  unfold expect
  exact div_nonneg (Finset.sum_nonneg fun n hn => mul_nonneg (wt_nonneg hz hx n) (h n hn))
    hZ.le

end linear

/-! ### The derivative rule -/

theorem hasDerivAt_wsum (f : (X → ℕ) → ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun z => ∑ n ∈ S, wt z x n * f n)
      ((∑ n ∈ S, wt z x n * (lenR n * f n)) / z) z := by
  have hterm : ∀ n ∈ S, HasDerivAt (fun z => wt z x n * f n)
      (wt z x n * (lenR n * f n) / z) z := by
    intro n _
    have e : (fun z => wt z x n * f n) = fun y => y ^ len n * coef x n * f n := by
      funext y; rw [wt_eq]
    rw [e]
    have h := ((hasDerivAt_pow (len n) z).mul_const (coef x n)).mul_const (f n)
    convert h using 1
    rw [wt_eq, lenR]
    rcases Nat.eq_zero_or_pos (len n) with h0 | hp
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, len n = k + 1 := ⟨len n - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have := HasDerivAt.fun_sum hterm
  rw [← Finset.sum_div] at this
  exact this

/-- `z d/dz E_z f = Cov_z(N, f)`. -/
theorem hasDerivAt_expect (f : (X → ℕ) → ℝ) {z : ℝ} (hz : z ≠ 0)
    (hZ : partition S x z ≠ 0) :
    HasDerivAt (fun z => expect S x z f) (cov S x z lenR f / z) z := by
  have h1 := hasDerivAt_wsum S x f hz
  have h2 : HasDerivAt (fun z => partition S x z) ((∑ n ∈ S, wt z x n * lenR n) / z) z := by
    have := hasDerivAt_wsum S x (fun _ => (1 : ℝ)) hz
    simpa [partition] using this
  have h := h1.div h2 hZ
  change HasDerivAt (fun z => (∑ n ∈ S, wt z x n * f n) / partition S x z) _ z
  convert h using 1
  unfold cov expect
  field_simp

theorem continuous_partition : Continuous fun z => partition S x z := by
  unfold partition
  simp_rw [wt_eq]
  fun_prop

theorem partition_pos {z : ℝ} (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i) (h0 : (0 : X → ℕ) ∈ S) :
    0 < partition S x z := by
  unfold partition
  have := Finset.single_le_sum (f := fun n => wt z x n) (fun n _ => wt_nonneg hz hx n) h0
  rw [wt_zero] at this
  linarith

/-! ### Regression of `U` on `N` -/

/-- `Var(U - ξ N) = Var U - 2 ξ Cov(N,U) + ξ² Var N`. -/
theorem var_sub_smul (z ξ : ℝ) (f g : (X → ℕ) → ℝ) :
    var S x z (fun n => f n - ξ * g n)
      = var S x z f - 2 * ξ * cov S x z g f + ξ ^ 2 * var S x z g := by
  unfold var cov
  have e1 : expect S x z (fun n => (f n - ξ * g n) * (f n - ξ * g n))
      = expect S x z (fun n => 1 * (f n * f n) + (-2 * ξ) * (g n * f n)
          + ξ ^ 2 * (g n * g n)) :=
    expect_congr fun n _ => by ring
  have e2 : expect S x z (fun n => f n - ξ * g n)
      = expect S x z (fun n => 1 * f n + (-ξ) * g n + 0 * f n) :=
    expect_congr fun n _ => by ring
  rw [e1, e2, expect_comb, expect_comb]
  ring

/-- The variance is the expected squared deviation. -/
theorem var_eq_expect_sq (z : ℝ) (hZ : partition S x z ≠ 0) (f : (X → ℕ) → ℝ) :
    var S x z f = expect S x z (fun n => (f n - expect S x z f) ^ 2) := by
  set μ := expect S x z f
  have e : expect S x z (fun n => (f n - μ) ^ 2)
      = expect S x z (fun n => 1 * (f n * f n) + (-2 * μ) * f n + μ ^ 2 * 1) :=
    expect_congr fun n _ => by ring
  rw [e, expect_comb, expect_const 1 hZ]
  unfold var cov
  ring

variable [DecidableEq X]

theorem wt_unit (z : ℝ) (x : X → ℝ) (i : X) : wt z x (unit i) = z * x i := by
  have h := wt_add_unit z x 0 i
  simpa [wt_zero] using h

theorem len_unit (i : X) : len (unit i) = 1 := by simp [len, unit]

theorem len_sub_unit (n : X → ℕ) (i : X) (h : 0 < n i) : len (n - unit i) + 1 = len n := by
  have := congrArg len (sub_unit_add_unit n i h)
  rwa [len_add, len_unit] at this

/-- The `x`-mass `U(n)` of labels insertable into `n`. -/
@[expose] noncomputable def ins (n : X → ℕ) : ℝ :=
  ∑ a, x a * if n + unit a ∈ S then 1 else 0

/-- The expected number of repairs for a fresh root of law `x`: positions whose deletion makes
a non-insertable root insertable. -/
@[expose] noncomputable def pdel (n : X → ℕ) : ℝ :=
  ∑ a, x a * ∑ i, (n i : ℝ) * if n + unit a ∉ S ∧ n - unit i + unit a ∈ S then 1 else 0

/-! ### The normalized insertion identity and the moments -/

variable {S x}

section moments

variable (hS : ∀ n i, n + unit i ∈ S → n ∈ S) (z : ℝ)
include hS

/-- **Lemma 3.1**, normalized. -/
theorem expect_insertion (F : (X → ℕ) → X → ℝ) :
    expect S x z (fun n => ∑ i, (n i : ℝ) * F (n - unit i) i)
      = z * expect S x z (fun n => ∑ i, x i * if n + unit i ∈ S then F n i else 0) := by
  unfold expect
  rw [insertion_identity S hS z x F]
  ring

/-- `E N = z w`. -/
theorem expect_len : expect S x z lenR = z * expect S x z (ins S x) := by
  have h := expect_insertion (x := x) hS z (fun _ _ => (1 : ℝ))
  simp only [mul_one] at h
  have e : (lenR : (X → ℕ) → ℝ) = fun n => ∑ i, (n i : ℝ) := by
    funext n; simp [lenR, len]
  rw [e]
  exact h

/-- `E N² = z E[N U] + z E U`. -/
theorem expect_len_sq :
    expect S x z (fun n => lenR n * lenR n)
      = z * expect S x z (fun n => lenR n * ins S x n) + z * expect S x z (ins S x) := by
  have h := expect_insertion (x := x) hS z (fun n _ => lenR n + 1)
  have hl : ∀ n : X → ℕ, (∑ i, (n i : ℝ) * (lenR (n - unit i) + 1)) = lenR n * lenR n := by
    intro n
    have : ∀ i, (n i : ℝ) * (lenR (n - unit i) + 1) = (n i : ℝ) * lenR n := by
      intro i
      rcases Nat.eq_zero_or_pos (n i) with h0 | hp
      · simp [h0]
      · have := len_sub_unit n i hp
        unfold lenR
        rw [← this]; push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul]
    simp [lenR, len]
  have hr : ∀ n : X → ℕ, (∑ i, x i * if n + unit i ∈ S then lenR n + 1 else 0)
      = 1 * (lenR n * ins S x n) + 1 * ins S x n + 0 * ins S x n := by
    intro n
    unfold ins
    rw [Finset.mul_sum]
    simp only [zero_mul, add_zero, one_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  simp only [hl, hr] at h
  rw [h, expect_comb]
  ring

/-- `E ∑ᵢ nᵢ U(n - eᵢ) = z E U²`. -/
theorem expect_ins_shift :
    expect S x z (fun n => ∑ i, (n i : ℝ) * ins S x (n - unit i))
      = z * expect S x z (fun n => ins S x n * ins S x n) := by
  have h := expect_insertion (x := x) hS z (fun n _ => ins S x n)
  rw [h]
  congr 2
  funext n
  unfold ins
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- The deletion count: `∑ⱼ U(n - e_{iⱼ}) = N U(n) + P_del(n)` for every feasible `n`. -/
theorem deletion_count (n : X → ℕ) :
    ∑ i, (n i : ℝ) * ins S x (n - unit i) = lenR n * ins S x n + pdel S x n := by
  have key : ∀ a i, (n i : ℝ) * (if n - unit i + unit a ∈ S then 1 else 0)
      = (n i : ℝ) * (if n + unit a ∈ S then 1 else 0)
        + (n i : ℝ) * (if n + unit a ∉ S ∧ n - unit i + unit a ∈ S then 1 else 0) := by
    intro a i
    rcases Nat.eq_zero_or_pos (n i) with h0 | hp
    · simp [h0]
    · by_cases ha : n + unit a ∈ S
      · have e : n - unit i + unit a + unit i = n + unit a := by
          rw [add_assoc, add_comm (unit a), ← add_assoc, sub_unit_add_unit n i hp]
        have : n - unit i + unit a ∈ S := hS _ _ (e ▸ ha)
        simp [ha, this]
      · simp [ha]
  unfold ins pdel lenR len
  push_cast
  calc ∑ i, (n i : ℝ) * ∑ a, x a * (if n - unit i + unit a ∈ S then 1 else 0)
      = ∑ a, x a * ∑ i, (n i : ℝ) * (if n - unit i + unit a ∈ S then 1 else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ a, (x a * ∑ i, (n i : ℝ) * (if n + unit a ∈ S then 1 else 0)
          + x a * ∑ i, (n i : ℝ) *
            (if n + unit a ∉ S ∧ n - unit i + unit a ∈ S then 1 else 0)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        simp_rw [key a]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]
        ring

/-- `Var N = z (w + Cov(N, U))`, i.e. `Var N = z (w - u)` with `u = -Cov(N,U)`. -/
theorem var_len : var S x z lenR = z * (expect S x z (ins S x) + cov S x z lenR (ins S x)) := by
  unfold var cov
  rw [expect_len_sq hS z, expect_len hS z]
  ring

/-- `E P_del = z Var U - Cov(N, U)`, i.e. `P_del = u + z Var U`. -/
theorem expect_pdel :
    expect S x z (pdel S x) = z * var S x z (ins S x) - cov S x z lenR (ins S x) := by
  have h1 := expect_ins_shift (x := x) hS z
  have h2 : expect S x z (fun n => ∑ i, (n i : ℝ) * ins S x (n - unit i))
      = expect S x z (fun n => lenR n * ins S x n) + expect S x z (pdel S x) := by
    rw [← expect_add]
    exact expect_congr fun n _ => deletion_count hS n
  unfold var cov
  rw [expect_len hS z]
  linarith

end moments

/-! ### Positivity -/

theorem ins_le_one (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (n : X → ℕ) : ins S x n ≤ 1 := by
  unfold ins
  rw [← hsum]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs <;> nlinarith [hx a]

theorem ins_nonneg (hx : ∀ i, 0 ≤ x i) (n : X → ℕ) : 0 ≤ ins S x n := by
  unfold ins
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hx a) (by split_ifs <;> norm_num)

theorem ins_zero (hsum : ∑ i, x i = 1) (h1 : ∀ i, unit i ∈ S) : ins S x 0 = 1 := by
  unfold ins
  simp [h1, hsum]

/-- `Var N > 0`: the empty list and a singleton both have positive mass. -/
theorem var_len_pos {z : ℝ} (hz : 0 < z) (hx : ∀ i, 0 < x i) (h0 : (0 : X → ℕ) ∈ S)
    (i : X) (hi : unit i ∈ S) : 0 < var S x z lenR := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hZ := partition_pos S x hz.le hx0 h0
  rw [var_eq_expect_sq S x z hZ.ne']
  set μ := expect S x z lenR
  unfold expect
  refine div_pos ?_ hZ
  have hne : (0 : X → ℕ) ≠ unit i := by
    intro h
    have := congrFun h i
    simp [unit] at this
  have hsub : ({0, unit i} : Finset (X → ℕ)) ⊆ S := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n => wt z x n * (lenR n - μ) ^ 2)
    (fun n _ _ => mul_nonneg (wt_nonneg hz.le hx0 n) (sq_nonneg _))
  rw [Finset.sum_pair hne] at hle
  have hl0 : lenR (0 : X → ℕ) = 0 := by simp [lenR, len]
  have hl1 : lenR (unit i) = 1 := by simp [lenR, len_unit]
  rw [wt_zero, wt_unit, hl0, hl1] at hle
  have hc : 0 < z * x i := mul_pos hz (hx i)
  have : 0 < 1 * (0 - μ) ^ 2 + z * x i * (1 - μ) ^ 2 := by
    rcases eq_or_ne μ 0 with h | h
    · rw [h]; norm_num; exact hc
    · have : 0 < (0 - μ) ^ 2 := by positivity
      nlinarith [sq_nonneg (1 - μ)]
  linarith

/-- `0 < w`. -/
theorem expect_ins_pos {z : ℝ} (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (h0 : (0 : X → ℕ) ∈ S) (h1 : ∀ i, unit i ∈ S) : 0 < expect S x z (ins S x) := by
  have hZ := partition_pos S x hz hx h0
  unfold expect
  refine div_pos ?_ hZ
  have := Finset.single_le_sum (f := fun n => wt z x n * ins S x n)
    (fun n _ => mul_nonneg (wt_nonneg hz hx n) (ins_nonneg hx n)) h0
  simp only [wt_zero, ins_zero hsum h1, one_mul] at this
  linarith

/-- `w ≤ 1`. -/
theorem expect_ins_le_one {z : ℝ} (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (h0 : (0 : X → ℕ) ∈ S) : expect S x z (ins S x) ≤ 1 := by
  have hZ := partition_pos S x hz hx h0
  calc expect S x z (ins S x) ≤ expect S x z (fun _ => 1) :=
        expect_mono hz hx hZ fun n _ => ins_le_one hx hsum n
    _ = 1 := expect_const 1 hZ.ne'

end

end Papers.turan_poisson_insertion
