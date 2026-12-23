/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Void
public import Papers.turan_poisson_insertion.Main

/-!
# Triples: notation and Lemma 5.2 for the Gibbs list

From now on `r = 3`, `ℓ = 2`. For labels `a, b, c` we write `W(a,b,c)` for
`W (e_a + e_b + e_c)`, `K(a,b) = ∫ W(a,b,c) dc` (`Kp`), `k = K/h` (`kn`), and `E*` for the
edge Palm law (`Estar`), the law on triples with density `W/p` against `x^{⊗3}`.

Main results (Lemma 5.2):
* `void_one`: for means `0 ≤ u ≤ z x`, under the product law and under the law conditioned on
  feasibility, the probability that no two positions complete `c` is at least
  `exp(-½ ∑_{a,b} W(c,a,b) u_a u_b) ≥ exp(-t²/2)`;
* `w_ge_w0`: `w(t) ≥ w₀ = exp(-t²/2)`;
* `void_two`: the probability that no position has label in `J` is at least
  `exp(-∫_J u) ≥ exp(-z x(J))`;
* `void_three`: under `μ_t` this probability is at most `exp(-z w₀ x(J))`.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Notation for triples -/

section defs

variable (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ)

/-- `W(a,b,c)` as a real indicator. -/
@[expose] noncomputable def Wi3 (a b c : X) : ℝ := Wi W (unit a + unit b + unit c)

/-- The pair codegree `K(a,b) = ∫ W(a,b,c) dc`. -/
@[expose] noncomputable def Kp (a b : X) : ℝ := ∑ c, x c * Wi3 W a b c

/-- The normalized pair codegree `k(a,b) = K(a,b)/h`. -/
@[expose] noncomputable def kn (a b : X) : ℝ := Kp W x a b / h

/-- The edge Palm expectation `E*[f(a,b,c)]` of a function of a triple. -/
@[expose] noncomputable def Estar (f : X → X → X → ℝ) : ℝ :=
  (∑ a, ∑ b, ∑ c, x a * x b * x c * Wi3 W a b c * f a b c) / pmass 2 W x

/-- The relation "`a, b` complete `c` to a forbidden triple". -/
@[expose] def Cmp3 (c : X) (a b : X) : Prop := W (unit a + unit b + unit c)

/-- The labels completing the pair `a, b`. -/
@[expose] noncomputable def Jp (a b : X) : Finset X := by
  classical exact univ.filter fun c => W (unit a + unit b + unit c)

/-- `w₀ = exp(-t²/2)`. -/
@[expose] noncomputable def w0 (t : ℝ) : ℝ := exp (-(t ^ 2 / 2))

end defs

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

omit [Fintype X] in
theorem unit3_comm (a b c : X) :
    unit a + unit b + unit c = unit b + unit a + unit c ∧
      unit a + unit b + unit c = unit a + unit c + unit b := by
  constructor <;> abel

omit [Fintype X] in
theorem Wi3_swap12 (a b c : X) : Wi3 W a b c = Wi3 W b a c := by
  unfold Wi3; rw [(unit3_comm a b c).1]

omit [Fintype X] in
theorem Wi3_swap23 (a b c : X) : Wi3 W a b c = Wi3 W a c b := by
  unfold Wi3; rw [(unit3_comm a b c).2]

omit [Fintype X] in
theorem Wi3_rot (a b c : X) : Wi3 W a b c = Wi3 W b c a := by
  rw [Wi3_swap12, Wi3_swap23]

theorem Kp_comm (a b : X) : Kp W x a b = Kp W x b a := by
  unfold Kp; simp_rw [Wi3_swap12 a b]

omit [Fintype X] in
theorem Wi3_nonneg (a b c : X) : 0 ≤ Wi3 W a b c := Wi_nonneg _

omit [Fintype X] in
theorem Wi3_le_one (a b c : X) : Wi3 W a b c ≤ 1 := Wi_le_one _

theorem Kp_nonneg (hx : ∀ i, 0 ≤ x i) (a b : X) : 0 ≤ Kp W x a b :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hx c) (Wi3_nonneg a b c)

theorem kn_nonneg (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) (a b : X) : 0 ≤ kn W x h a b :=
  div_nonneg (Kp_nonneg hx a b) hh.le

theorem tint_three (G : (X → ℕ) → ℝ) :
    tint x 3 G = ∑ a, ∑ b, ∑ c, x a * x b * x c * G (unit a + unit b + unit c) := by
  rw [tint_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tint_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tint_one, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : unit c + unit b + unit a = unit a + unit b + unit c := by abel
  rw [this]; ring

theorem tint_two (G : (X → ℕ) → ℝ) :
    tint x 2 G = ∑ a, ∑ b, x a * x b * G (unit a + unit b) := by
  rw [tint_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tint_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm (unit b)]; ring

theorem pmass_eq_sum3 : pmass 2 W x = ∑ a, ∑ b, ∑ c, x a * x b * x c * Wi3 W a b c := by
  rw [pmass_eq_tint, tint_three]; rfl

/-- Regularity for triples: `∫∫ W(a,b,c) db dc = p`. -/
theorem regular3 (hreg : Regular 2 W x) (a : X) :
    ∑ b, ∑ c, x b * x c * Wi3 W a b c = pmass 2 W x := by
  rw [← regular_tint hreg a, tint_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Wi3_rot]; rfl

theorem regularK (hreg : Regular 2 W x) (a : X) : ∑ b, x b * Kp W x a b = pmass 2 W x := by
  rw [← regular3 hreg a]
  unfold Kp
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem Estar_one (hp : pmass 2 W x ≠ 0) : Estar W x (fun _ _ _ => 1) = 1 := by
  unfold Estar; simp only [mul_one]; rw [← pmass_eq_sum3]; exact div_self hp

/-! ### Feasible lists of triples -/

theorem lists_subset_box : lists 2 W ⊆ (box 2 : Finset (X → ℕ)) := by
  classical
  unfold lists box
  convert Finset.filter_subset _ _

theorem lists_le (hdiag : ∀ i, W (Pi.single i 3)) {n m : X → ℕ} (hm : m ∈ lists 2 W)
    (hnm : n ≤ m) : n ∈ lists 2 W := by
  have e : n + (m - n) = m := by
    funext i
    have hi : n i ≤ m i := hnm i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have hm' : n + (m - n) ∈ lists 2 W := by rw [e]; exact hm
  exact lists_down_add hdiag n (m - n) hm'

theorem len_two_eq {b : X → ℕ} (hb : len b = 2) :
    ∃ j l, b = unit j + unit l := by
  obtain ⟨y, hy⟩ := exists_cnt_eq b hb
  refine ⟨y 0, y 1, ?_⟩
  rw [← hy]
  funext i
  simp only [cnt, Fin.sum_univ_two, Pi.add_apply, unit, Pi.single_apply]
  have e0 : (i = y 0) ↔ (y 0 = i) := eq_comm
  have e1 : (i = y 1) ↔ (y 1 = i) := eq_comm
  simp only [e0, e1]

/-- A feasible list in which no two positions complete `a` accepts `a`. -/
theorem insert_of_noPair (hdiag : ∀ i, W (Pi.single i 3)) {n : X → ℕ} (hn : n ∈ lists 2 W)
    {a : X} (hP : NoPair (Cmp3 W a) n) : n + unit a ∈ lists 2 W := by
  by_contra hf
  obtain ⟨b, hbn, hbl, hW⟩ := fail_has_edge hdiag hn hf
  obtain ⟨j, l, rfl⟩ := len_two_eq hbl
  exact hP j l hW hbn

omit [DecidableEq X] in
theorem expect_scale (S : Finset (X → ℕ)) (z : ℝ) (f : (X → ℕ) → ℝ) :
    expect S x z f = expect S (fun a => z * x a) 1 f := by
  unfold expect partition wt
  simp only [one_mul]

omit [DecidableEq X] in
theorem partition_scale (S : Finset (X → ℕ)) (z : ℝ) :
    partition S x z = partition S (fun a => z * x a) 1 := by
  unfold partition wt
  simp only [one_mul]

omit [DecidableEq X] in
theorem sum_indR_mem (J : Finset X) (f : X → ℝ) : ∑ i, f i * indR (i ∈ J) = ∑ i ∈ J, f i := by
  rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => by simp [indR, hi])]
  exact Finset.sum_congr rfl fun i hi => by simp [indR, hi]

/-! ### Lemma 5.2 (1) -/

section void

variable (hdiag : ∀ i, W (Pi.single i 3)) (hx : ∀ i, 0 < x i) (hreg : Regular 2 W x)
  (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)

omit [Fintype X] in
theorem cmp3_symm (c : X) : ∀ a b, Cmp3 W c a b → Cmp3 W c b a := by
  intro a b hab; unfold Cmp3 at *; rwa [add_comm (unit b)]

include hreg hhp in
/-- The exponent comparison `∑ W(c,a,b) u_a u_b ≤ z² p = t²` for `0 ≤ u ≤ z x`. -/
theorem exponent_le {z : ℝ} {u : X → ℝ} (hu0 : ∀ a, 0 ≤ u a) (huz : ∀ a, u a ≤ z * x a)
    (c : X) : ∑ a, ∑ b, indR (Cmp3 W c a b) * (u a * u b) ≤ (z * h) ^ 2 := by
  have hxz : ∀ a, 0 ≤ z * x a := fun a => (hu0 a).trans (huz a)
  calc ∑ a, ∑ b, indR (Cmp3 W c a b) * (u a * u b)
      ≤ ∑ a, ∑ b, indR (Cmp3 W c a b) * ((z * x a) * (z * x b)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul (huz a) (huz b) (hu0 b) (hxz a))
          (indR_nonneg _)
    _ = z ^ 2 * ∑ a, ∑ b, x a * x b * Wi3 W c a b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have : indR (Cmp3 W c a b) = Wi3 W c a b := by
          unfold Wi3 Cmp3 indR Wi
          rw [show unit a + unit b + unit c = unit c + unit a + unit b by abel]
        rw [this]; ring
    _ = (z * h) ^ 2 := by rw [regular3 hreg c, ← hhp]; ring

include hreg hhp in
/-- **Lemma 5.2(1)**, product law: for means `0 ≤ u ≤ z x`, the probability that no two
positions complete `c` is at least `exp(-½ ∑ W(c,a,b) u_a u_b) ≥ exp(-t²/2)`, `t = z h`. -/
theorem void_one_product {z : ℝ} {u : X → ℝ} (hu0 : ∀ a, 0 ≤ u a)
    (huz : ∀ a, u a ≤ z * x a) (c : X) {B : ℕ} (hB : 1 ≤ B) :
    w0 (z * h) ≤ exp (-(1 / 2 * ∑ a, ∑ b, indR (Cmp3 W c a b) * (u a * u b))) ∧
      exp (-(1 / 2 * ∑ a, ∑ b, indR (Cmp3 W c a b) * (u a * u b)))
        ≤ expect (box B) u 1 (fun n => indR (NoPair (Cmp3 W c) n)) := by
  refine ⟨?_, noPair_ge hB hu0 _ (cmp3_symm c)⟩
  unfold w0
  rw [exp_le_exp]
  have := exponent_le hreg hhp hu0 huz c
  linarith

include hdiag hreg hhp in
/-- **Lemma 5.2(1)**, conditioned on feasibility. -/
theorem void_one {z : ℝ} {u : X → ℝ} (hu0 : ∀ a, 0 ≤ u a) (huz : ∀ a, u a ≤ z * x a)
    (c : X) :
    w0 (z * h) ≤ exp (-(1 / 2 * ∑ a, ∑ b, indR (Cmp3 W c a b) * (u a * u b))) ∧
      exp (-(1 / 2 * ∑ a, ∑ b, indR (Cmp3 W c a b) * (u a * u b)))
        ≤ expect (lists 2 W) u 1 (fun n => indR (NoPair (Cmp3 W c) n)) := by
  obtain ⟨h1, h2⟩ := void_one_product hreg hhp hu0 huz c (by norm_num : 1 ≤ 2)
  refine ⟨h1, h2.trans ?_⟩
  exact harris_cond 2 hu0 lists_subset_box (fun n m hm hnm => lists_le hdiag hm hnm)
    (zero_mem_lists hdiag) (decr_ind (noPair_decr _))

omit hx in
include hdiag hreg hh hhp in
/-- **`w ≥ w₀`**: `w(t) ≥ exp(-t²/2)`. -/
theorem w_ge_w0 (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) {t : ℝ} (ht : 0 < t) :
    w0 t ≤ wF 2 W x h t := by
  classical
  set S := lists 2 W
  set z := t / h
  have hz : 0 ≤ z := (div_pos ht hh).le
  have hzt : z * h = t := by simp only [z]; field_simp
  set u : X → ℝ := fun a => z * x a
  have hu0 : ∀ a, 0 ≤ u a := fun a => mul_nonneg hz (hx0 a)
  have hZ : 0 < partition S u 1 := partition_pos _ _ zero_le_one hu0 (zero_mem_lists hdiag)
  unfold wF
  rw [expect_scale]
  have hmono : expect S u 1 (fun n => ∑ a, x a * indR (NoPair (Cmp3 W a) n))
      ≤ expect S u 1 (ins S x) := by
    refine expect_mono zero_le_one hu0 hZ fun n hn => ?_
    unfold ins
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hx0 a)
    by_cases hP : NoPair (Cmp3 W a) n
    · have hm : n + unit a ∈ S := insert_of_noPair hdiag hn hP
      rw [indR_of hP]; simp [hm]
    · rw [indR_of_not hP]; split_ifs <;> norm_num
  refine le_trans ?_ hmono
  rw [expect_sum]
  simp_rw [expect_mul_left]
  calc w0 t = ∑ a, x a * w0 t := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
        have := void_one hdiag hreg hhp hu0 (fun b => le_refl (u b)) a
        rw [hzt] at this
        exact this.1.trans this.2) (hx0 a)

include hdiag in
/-- **Lemma 5.2(2)**: for means `0 ≤ u ≤ z x`, the probability, under the product law and
under the law conditioned on feasibility, that no position has label in `J` is at least
`exp(-∫_J u) ≥ exp(-z x(J))`. -/
theorem void_two {z : ℝ} {u : X → ℝ} (hu0 : ∀ a, 0 ≤ u a) (huz : ∀ a, u a ≤ z * x a)
    (J : Finset X) :
    exp (-(z * ∑ a ∈ J, x a)) ≤ exp (-∑ a ∈ J, u a) ∧
      exp (-∑ a ∈ J, u a) ≤ expect (box 2) u 1 (fun n => indR (NoneIn J n)) ∧
      exp (-∑ a ∈ J, u a) ≤ expect (lists 2 W) u 1 (fun n => indR (NoneIn J n)) := by
  have h1 : exp (-(z * ∑ a ∈ J, x a)) ≤ exp (-∑ a ∈ J, u a) := by
    rw [exp_le_exp, Finset.mul_sum, neg_le_neg_iff]
    exact Finset.sum_le_sum fun a _ => huz a
  have h2 := noneIn_ge 2 hu0 J
  refine ⟨h1, h2, h2.trans ?_⟩
  exact harris_cond 2 hu0 lists_subset_box (fun n m hm hnm => lists_le hdiag hm hnm)
    (zero_mem_lists hdiag) (decr_ind (noneIn_decr J))

omit hx in
include hdiag hreg hhp in
/-- **Lemma 5.2(3)**: under `μ_t`, the probability that no position has label in `J` is at
most `exp(-z w₀ x(J))`. -/
theorem void_three (hx0 : ∀ i, 0 ≤ x i) {z : ℝ} (hz : 0 < z) (J : Finset X) :
    expect (lists 2 W) x z (fun n => indR (NoneIn J n))
      ≤ exp (-(z * w0 (z * h) * ∑ a ∈ J, x a)) := by
  classical
  set S := lists 2 W
  set uy : ℝ → X → ℝ := fun y a => if a ∈ J then y * (z * x a) else z * x a
  set NJ : (X → ℕ) → ℕ := fun n => ∑ a ∈ J, n a
  set c : (X → ℕ) → ℝ := fun n => wt 1 (uy 1) n
  set Zf : ℝ → ℝ := fun y => partition S (uy y) 1
  set cJ := z * w0 (z * h) * ∑ a ∈ J, x a
  have huy1 : uy 1 = fun a => z * x a := by funext a; simp [uy]
  have hwt : ∀ y n, wt 1 (uy y) n = y ^ NJ n * c n := by
    intro y n
    simp only [c, wt, NJ]
    rw [← Finset.prod_pow_eq_pow_sum]
    have e : ∏ a ∈ J, y ^ n a = ∏ a, (if a ∈ J then y ^ n a else 1) := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases ha : a ∈ J
    · simp only [uy, ha, ite_true, one_mul, mul_pow]; ring
    · simp only [uy, ha, ite_false, one_mul]
  have hZf : ∀ y, Zf y = ∑ n ∈ S, y ^ NJ n * c n := fun y => by
    simp only [Zf, partition, hwt]
  have huy0 : ∀ y, 0 ≤ y → ∀ a, 0 ≤ uy y a := by
    intro y hy a; simp only [uy]
    split_ifs
    · exact mul_nonneg hy (mul_nonneg hz.le (hx0 a))
    · exact mul_nonneg hz.le (hx0 a)
  have huyz : ∀ y, y ≤ 1 → 0 ≤ y → ∀ a, uy y a ≤ z * x a := by
    intro y hy1 hy0 a; simp only [uy]
    split_ifs
    · have := mul_nonneg hz.le (hx0 a); nlinarith
    · exact le_rfl
  have hS : ∀ n i, n + unit i ∈ S → n ∈ S := fun n i h => lists_down hdiag n i h
  have hcn : ∀ n, c n = wt z x n := fun n => by simp only [c, huy1, wt, one_mul]
  -- the endpoints
  have hZ1 : Zf 1 = partition S x z := by simp only [Zf]; rw [huy1, partition_scale (x := x) S z]
  have hZ0 : Zf 0 = ∑ n ∈ S, wt z x n * indR (NoneIn J n) := by
    rw [hZf]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hcn]
    by_cases h0 : NoneIn J n
    · have : NJ n = 0 := Finset.sum_eq_zero h0
      rw [this, indR_of h0]; ring
    · have : NJ n ≠ 0 := fun hN => h0 (fun a ha => (Finset.sum_eq_zero_iff.1 hN) a ha)
      rw [zero_pow this, indR_of_not h0]; ring
  have hZpos : 0 < partition S x z := partition_pos S x hz.le hx0 (zero_mem_lists hdiag)
  have hZfpos : ∀ y, 0 ≤ y → 0 < Zf y := fun y hy =>
    partition_pos S _ zero_le_one (huy0 y hy) (zero_mem_lists hdiag)
  have hvoid : expect S x z (fun n => indR (NoneIn J n)) = Zf 0 / Zf 1 := by
    unfold expect; rw [hZ0, hZ1]
  -- the derivative of `Z`
  set Zd : ℝ → ℝ := fun y => ∑ n ∈ S, (NJ n : ℝ) * y ^ (NJ n - 1) * c n
  have hderiv : ∀ y, HasDerivAt Zf (Zd y) y := by
    intro y
    have e : Zf = fun y => ∑ n ∈ S, y ^ NJ n * c n := funext hZf
    rw [e]
    exact HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow (NJ n) y).mul_const (c n)
  have hyZd : ∀ y, y * Zd y = ∑ n ∈ S, wt 1 (uy y) n * (NJ n : ℝ) := by
    intro y
    simp only [Zd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hwt]
    rcases Nat.eq_zero_or_pos (NJ n) with h0 | hp
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, NJ n = k + 1 := ⟨NJ n - 1, by omega⟩
      rw [hk]; simp only [Nat.add_sub_cancel]; push_cast; ring
  -- the insertion identity for the modified means
  have hins : ∀ y, ∑ n ∈ S, wt 1 (uy y) n * (NJ n : ℝ)
      = y * z * ∑ i ∈ J, x i * ∑ n ∈ S, wt 1 (uy y) n * (if n + unit i ∈ S then 1 else 0) := by
    intro y
    have h := insertion_identity S hS 1 (uy y) (fun _ i => indR (i ∈ J))
    have eL : ∀ n : X → ℕ, ∑ i, (n i : ℝ) * indR (i ∈ J) = (NJ n : ℝ) := by
      intro n; simp only [NJ]; push_cast; exact sum_indR_mem J _
    have eR : ∀ n : X → ℕ, ∑ i, uy y i * (if n + unit i ∈ S then indR (i ∈ J) else 0)
        = ∑ i ∈ J, y * z * (x i * (if n + unit i ∈ S then 1 else 0)) := by
      intro n
      rw [← sum_indR_mem J]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ J
      · simp only [uy, hi, ite_true, indR_true]; split_ifs <;> ring
      · simp only [indR_of_not hi]; split_ifs <;> ring
    simp only [eL, eR, one_mul] at h
    rw [h, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  -- the lower bound `Z' ≥ c_J Z`
  have hlow : ∀ y, 0 ≤ y → y ≤ 1 → ∀ i,
      w0 (z * h) * Zf y ≤ ∑ n ∈ S, wt 1 (uy y) n * (if n + unit i ∈ S then 1 else 0) := by
    intro y hy0 hy1 i
    have hv := void_one hdiag hreg hhp (huy0 y hy0) (huyz y hy1 hy0) i
    have hm : expect S (uy y) 1 (fun n => indR (NoPair (Cmp3 W i) n))
        ≤ expect S (uy y) 1 (fun n => if n + unit i ∈ S then 1 else 0) := by
      refine expect_mono zero_le_one (huy0 y hy0) (hZfpos y hy0) fun n hn => ?_
      by_cases hP : NoPair (Cmp3 W i) n
      · have hm : n + unit i ∈ S := insert_of_noPair hdiag hn hP
        rw [indR_of hP]; simp [hm]
      · rw [indR_of_not hP]; split_ifs <;> norm_num
    have := hv.1.trans (hv.2.trans hm)
    unfold expect at this
    rw [le_div_iff₀ (hZfpos y hy0)] at this
    exact this
  have hZd : ∀ y, 0 < y → y < 1 → cJ * Zf y ≤ Zd y := by
    intro y hy0 hy1
    have h1 := hins y
    rw [← hyZd] at h1
    have h2 : y * z * ∑ i ∈ J, x i * (w0 (z * h) * Zf y) ≤ y * Zd y := by
      rw [h1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hlow y hy0.le hy1.le i) (hx0 i)) (by positivity)
    have e : y * z * ∑ i ∈ J, x i * (w0 (z * h) * Zf y) = y * (cJ * Zf y) := by
      rw [← Finset.sum_mul]; simp only [cJ]; ring
    rw [e] at h2
    exact le_of_mul_le_mul_left h2 hy0
  -- `exp(-c_J y) Z(y)` is nondecreasing on `[0,1]`
  set φ : ℝ → ℝ := fun y => exp (-(cJ * y)) * Zf y
  have hφ : ∀ y, HasDerivAt φ (exp (-(cJ * y)) * (Zd y - cJ * Zf y)) y := by
    intro y
    have h1 : HasDerivAt (fun y => exp (-(cJ * y))) (exp (-(cJ * y)) * (-cJ)) y := by
      have := ((hasDerivAt_id y).const_mul cJ).neg.exp
      exact this.congr_deriv (by simp)
    exact (h1.mul (hderiv y)).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun y _ => (hφ y).continuousAt.continuousWithinAt)
      (fun y _ => (hφ y).hasDerivWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    exact mul_nonneg (exp_pos _).le (by linarith [hZd y hy.1 hy.2])
  have h01 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [φ, mul_zero, neg_zero, exp_zero, one_mul, mul_one] at h01
  rw [hvoid, div_le_iff₀ (hZfpos 1 zero_le_one)]
  linarith

include hdiag in
/-- Lemma 5.2, last sentence: products of lower bounds for decreasing events are lower bounds
for their intersection, under the product law and under the law conditioned on feasibility. -/
theorem void_prod {κ : Type*} (s : Finset κ) {u : X → ℝ} (hu0 : ∀ a, 0 ≤ u a)
    (A : κ → (X → ℕ) → Prop) (hA : ∀ k ∈ s, ∀ n m, A k m → n ≤ m → A k n) (cb : κ → ℝ)
    (hc0 : ∀ k ∈ s, 0 ≤ cb k) (hc : ∀ k ∈ s, cb k ≤ expect (box 2) u 1 (fun n => indR (A k n))) :
    ∏ k ∈ s, cb k ≤ expect (box 2) u 1 (fun n => indR (∀ k ∈ s, A k n)) ∧
      ∏ k ∈ s, cb k ≤ expect (lists 2 W) u 1 (fun n => indR (∀ k ∈ s, A k n)) := by
  classical
  have hprod : (fun n => indR (∀ k ∈ s, A k n)) = fun n => ∏ k ∈ s, indR (A k n) := by
    funext n
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih (fun k hk => hA k (Finset.mem_insert_of_mem hk))
        (fun k hk => hc0 k (Finset.mem_insert_of_mem hk))
        (fun k hk => hc k (Finset.mem_insert_of_mem hk)), ← indR_and]
      congr 1
      simp [Finset.mem_insert, forall_eq_or_imp]
  have h1 : ∏ k ∈ s, cb k ≤ expect (box 2) u 1 (fun n => indR (∀ k ∈ s, A k n)) := by
    rw [hprod]
    exact (Finset.prod_le_prod₀ hc0 hc).trans (harris_prod s 2 hu0 _
      (fun k hk => decr_ind (hA k hk)) (fun k _ n _ => indR_nonneg _))
  refine ⟨h1, h1.trans ?_⟩
  exact harris_cond 2 hu0 lists_subset_box (fun n m hm hnm => lists_le hdiag hm hnm)
    (zero_mem_lists hdiag) (decr_ind fun n m hm hnm k hk => hA k hk n m (hm k hk) hnm)

end void

/-! ### Equation (5.1) and the initial estimate (5.2) -/

section initial

variable (hdiag : ∀ i, W (Pi.single i 3)) (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1)
  (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)

theorem sum_Jp (a b : X) : ∑ c ∈ Jp W a b, x c = Kp W x a b := by
  classical
  unfold Jp Kp Wi3 Wi
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

include hdiag hx hreg hh hhp in
/-- **Equation (5.1)**: `Z_{ab} ≤ exp(-t w₀ k(a,b))`. -/
theorem Zab_le {t : ℝ} (ht : 0 < t) (a b : X) :
    ZF 2 W x h t (unit a + unit b) ≤ exp (-(t * w0 t * kn W x h a b)) := by
  classical
  set z := t / h
  have hz : 0 < z := div_pos ht hh
  have hzt : z * h = t := by simp only [z]; field_simp
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hZ : 0 < partition (lists 2 W) x z := partition_pos _ _ hz.le hx0 (zero_mem_lists hdiag)
  have hmono : ZF 2 W x h t (unit a + unit b)
      ≤ expect (lists 2 W) x z (fun n => indR (NoneIn (Jp W a b) n)) := by
    unfold ZF
    refine expect_mono hz.le hx0 hZ fun n _ => ?_
    by_cases hf : n + (unit a + unit b) ∈ lists 2 W
    · have hv : NoneIn (Jp W a b) n := by
        intro c hc
        by_contra hnc
        have hWc : W (unit a + unit b + unit c) := by
          unfold Jp at hc; simpa using hc
        rw [mem_lists hdiag] at hf
        refine hf (unit a + unit b + unit c) (fun i => ?_) (by simp [len_add, len_unit]) hWc
        have : unit c i ≤ n i := by
          by_cases hi : i = c
          · subst hi; rw [unit_apply_self]; omega
          · rw [unit_apply_ne hi]; omega
        simp only [Pi.add_apply]; omega
      rw [indR_of hv]; simp [hf]
    · simp only [hf, ite_false]; exact indR_nonneg _
  refine hmono.trans ((void_three hdiag hreg hhp hx0 hz _).trans ?_)
  rw [exp_le_exp, neg_le_neg_iff, sum_Jp, hzt]
  unfold kn
  rw [le_iff_eq_or_lt]; left
  simp only [z]; field_simp

theorem Estar_add (f g : X → X → X → ℝ) :
    Estar W x (fun a b c => f a b c + g a b c) = Estar W x f + Estar W x g := by
  unfold Estar
  rw [← add_div]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib]

theorem Estar_smul (r : ℝ) (f : X → X → X → ℝ) :
    Estar W x (fun a b c => r * f a b c) = r * Estar W x f := by
  unfold Estar
  rw [mul_div_assoc']
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem Estar_const (hp : pmass 2 W x ≠ 0) (r : ℝ) : Estar W x (fun _ _ _ => r) = r := by
  have := Estar_smul (W := W) (x := x) r (fun _ _ _ => 1)
  simp only [mul_one] at this
  rw [this, Estar_one hp, mul_one]

theorem Estar_mono (hx0 : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) {f g : X → X → X → ℝ}
    (hfg : ∀ a b c, W (unit a + unit b + unit c) → f a b c ≤ g a b c) :
    Estar W x f ≤ Estar W x g := by
  unfold Estar
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  by_cases hW : W (unit a + unit b + unit c)
  · exact mul_le_mul_of_nonneg_left (hfg a b c hW)
      (mul_nonneg (mul_nonneg (mul_nonneg (hx0 a) (hx0 b)) (hx0 c)) (Wi3_nonneg a b c))
  · have : Wi3 W a b c = 0 := by simp [Wi3, Wi, hW]
    simp [this]

theorem Estar_swap23 (f : X → X → X → ℝ) :
    Estar W x (fun a b c => f a c b) = Estar W x f := by
  classical
  unfold Estar
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Wi3_swap23 a c b]; ring

theorem Estar_rot (f : X → X → X → ℝ) :
    Estar W x (fun a b c => f b c a) = Estar W x f := by
  classical
  unfold Estar
  congr 1
  -- `∑_a ∑_b ∑_c g(a,b,c) f(b,c,a) = ∑_b ∑_c ∑_a …`
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Wi3_rot a b c]; ring

/-- `(1 - e^{-x}) + (1 - e^{-y}) + (1 - e^{-w}) ≥ 1 - e^{-(x+y+w)}` for `x, y, w ≥ 0`. -/
theorem three_exp_le {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    exp (-p) + exp (-q) + exp (-r) ≤ 2 + exp (-(p + q + r)) := by
  have e : exp (-(p + q + r)) = exp (-p) * exp (-q) * exp (-r) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [e]
  have hA : exp (-p) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have hB : exp (-q) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have hC : exp (-r) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have hA0 := (exp_pos (-p)).le
  have hB0 := (exp_pos (-q)).le
  have hC0 := (exp_pos (-r)).le
  have hAB : exp (-p) * exp (-q) ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB),
    mul_nonneg (sub_nonneg.2 hC) (sub_nonneg.2 hAB)]

include hdiag hx hsum hreg hh hhp in
/-- **The initial estimate (5.2)**: for `0 < s` with `v = 1 - s²/2 > 0`,
`1 - R(s) ≥ ⅓ E* B(σ) - C` with `B(u) = (1 - e^{-s v u})/v²` and `C = v^{-2} - 1`,
where `σ` is the sum of the three normalized pair codegrees of a Palm edge. -/
theorem initial_estimate {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 < 2) :
    1 / 3 * Estar W x (fun a b c => (1 - exp (-(s * (1 - s ^ 2 / 2) *
        (kn W x h a b + kn W x h a c + kn W x h b c)))) / (1 - s ^ 2 / 2) ^ 2)
      - ((1 - s ^ 2 / 2)⁻¹ ^ 2 - 1) ≤ 1 - RF 2 W x h s := by
  set v := 1 - s ^ 2 / 2 with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hp : 0 < pmass 2 W x := by rw [← hhp]; positivity
  -- `w ≥ w₀ ≥ v`
  have hw0 : v ≤ w0 s := by
    unfold w0; have := add_one_le_exp (-(s ^ 2 / 2)); rw [hv]; linarith
  have hw := (w_ge_w0 hdiag hreg hh hhp hx0 hsum hs)
  have hwv : v ≤ wF 2 W x h s := hw0.trans hw
  -- `R ≤ (1 - L)/w²` and `1 - L = E* Z_ab`
  have hq := one_sub_wF_le hdiag hx hsum hh hreg hhp hs
  have hL : 1 - LF 2 W x h s = Estar W x (fun a b _ => ZF 2 W x h s (unit a + unit b)) := by
    unfold LF LFk
    rw [show 2 + 1 - 2 = 1 by rfl, tint_two]
    simp_rw [tint_one]
    have e1 : ∑ a, ∑ b, x a * x b * ((∑ c, x c * Wi W (unit a + unit b + unit c))
          * (1 - ZF 2 W x h s (unit a + unit b)))
        = pmass 2 W x - ∑ a, ∑ b, ∑ c, x a * x b * x c * Wi3 W a b c
            * ZF 2 W x h s (unit a + unit b) := by
      rw [pmass_eq_sum3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold Wi3; ring
    rw [e1, sub_div, div_self hp.ne']
    unfold Estar; ring
  have hR : RF 2 W x h s ≤ Estar W x (fun a b _ => ZF 2 W x h s (unit a + unit b))
      / wF 2 W x h s ^ 2 := by
    rw [← hL]
    unfold RF
    have hwpos : 0 < wF 2 W x h s := hv0.trans_le hwv
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) * (1 - wF 2 W x h s) ≤ s ^ 2 * (1 - LF 2 W x h s) := by
      have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [h2] at hq; linarith [hq]
    have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [h2]
    nlinarith [sq_nonneg (wF 2 W x h s)]
  -- `Z_ab ≤ exp(-s v k(a,b))`
  set e : X → X → ℝ := fun a b => exp (-(s * v * kn W x h a b))
  have hZ : Estar W x (fun a b _ => ZF 2 W x h s (unit a + unit b))
      ≤ Estar W x (fun a b _ => e a b) := by
    refine Estar_mono hx0 hp fun a b _ _ => (Zab_le hdiag hx hreg hh hhp hs a b).trans ?_
    rw [exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw0 hs.le)
      (kn_nonneg hx0 hh a b)
  -- exchangeability and `∑ e_i ≤ 2 + e^{-s v σ}`
  have hex : Estar W x (fun a b _ => e a b) = 1 / 3 * Estar W x
      (fun a b c => e a b + e a c + e b c) := by
    have h1 : Estar W x (fun a b c => e a c) = Estar W x (fun a b _ => e a b) :=
      Estar_swap23 (fun a b _ => e a b)
    have h2 : Estar W x (fun a b c => e b c) = Estar W x (fun a b _ => e a b) :=
      Estar_rot (fun a b _ => e a b)
    rw [Estar_add, Estar_add, h1, h2]; ring
  have hsum3 : Estar W x (fun a b c => e a b + e a c + e b c)
      ≤ Estar W x (fun a b c => 2 + exp (-(s * v * (kn W x h a b + kn W x h a c
          + kn W x h b c)))) := by
    refine Estar_mono hx0 hp fun a b c _ => ?_
    have := three_exp_le (mul_nonneg (mul_nonneg hs.le hv0.le) (kn_nonneg (W := W) hx0 hh a b))
      (mul_nonneg (mul_nonneg hs.le hv0.le) (kn_nonneg (W := W) hx0 hh a c))
      (mul_nonneg (mul_nonneg hs.le hv0.le) (kn_nonneg (W := W) hx0 hh b c))
    simp only [e]
    convert this using 3; ring
  set Es := Estar W x (fun a b c => exp (-(s * v * (kn W x h a b + kn W x h a c
    + kn W x h b c))))
  have hB : Estar W x (fun a b c => (1 - exp (-(s * v * (kn W x h a b + kn W x h a c
        + kn W x h b c)))) / v ^ 2) = (1 - Es) / v ^ 2 := by
    have := Estar_smul (W := W) (x := x) (1 / v ^ 2) (fun a b c => 1 - exp (-(s * v *
      (kn W x h a b + kn W x h a c + kn W x h b c))))
    have e2 : Estar W x (fun a b c => 1 - exp (-(s * v * (kn W x h a b + kn W x h a c
        + kn W x h b c)))) = 1 - Es := by
      have := Estar_add (W := W) (x := x) (fun _ _ _ => 1) (fun a b c => -exp (-(s * v *
        (kn W x h a b + kn W x h a c + kn W x h b c))))
      have h3 := Estar_smul (W := W) (x := x) (-1) (fun a b c => exp (-(s * v *
        (kn W x h a b + kn W x h a c + kn W x h b c))))
      simp only [neg_one_mul] at h3
      simp only [← sub_eq_add_neg] at this
      rw [this, Estar_const hp.ne', h3]; ring
    rw [show (fun a b c => (1 - exp (-(s * v * (kn W x h a b + kn W x h a c + kn W x h b c))))
      / v ^ 2) = fun a b c => 1 / v ^ 2 * (1 - exp (-(s * v * (kn W x h a b + kn W x h a c
        + kn W x h b c)))) by funext a b c; ring, this, e2]
    ring
  have h2 : Estar W x (fun a b c => 2 + exp (-(s * v * (kn W x h a b + kn W x h a c
      + kn W x h b c)))) = 2 + Es := by
    rw [Estar_add, Estar_const hp.ne']
  rw [hB]
  have hRv : RF 2 W x h s ≤ (1 / 3 * (2 + Es)) / v ^ 2 := by
    refine hR.trans ?_
    have hwpos : 0 < wF 2 W x h s := hv0.trans_le hwv
    have hnum : Estar W x (fun a b _ => ZF 2 W x h s (unit a + unit b)) ≤ 1 / 3 * (2 + Es) := by
      calc _ ≤ _ := hZ
        _ = _ := hex
        _ ≤ 1 / 3 * (2 + Es) := by rw [← h2]; linarith [hsum3]
    have hnum0 : 0 ≤ Estar W x (fun a b _ => ZF 2 W x h s (unit a + unit b)) := by
      unfold Estar
      refine div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx0 a)
          (hx0 b)) (hx0 c)) (Wi3_nonneg a b c)) ?_) hp.le
      exact ZF_nonneg hdiag hx hh hs _
    calc _ ≤ Estar W x (fun a b _ => ZF 2 W x h s (unit a + unit b)) / v ^ 2 :=
          div_le_div_of_nonneg_left hnum0 (by positivity)
            (pow_le_pow_left₀ hv0.le hwv 2)
      _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  have e3 : (1 / 3 * (2 + Es)) / v ^ 2 = 1 - (1 / 3 * ((1 - Es) / v ^ 2) - (v⁻¹ ^ 2 - 1)) := by
    field_simp; ring
  linarith

include hdiag hx hsum hreg hh hhp in
/-- The initial estimate (5.2) at the paper's value `s = 0.0281`, `v = 1 - s²/2`. -/
theorem initial_estimate_0281 :
    1 / 3 * Estar W x (fun a b c => (1 - exp (-((0.0281 : ℝ) * (1 - (0.0281 : ℝ) ^ 2 / 2) *
        (kn W x h a b + kn W x h a c + kn W x h b c)))) / (1 - (0.0281 : ℝ) ^ 2 / 2) ^ 2)
      - ((1 - (0.0281 : ℝ) ^ 2 / 2)⁻¹ ^ 2 - 1) ≤ 1 - RF 2 W x h 0.0281 :=
  initial_estimate hdiag hx hsum hreg hh hhp (by norm_num) (by norm_num)

/-- `v = 1 - s²/2 ≤ w₀(s) = e^{-s²/2}`. -/
theorem v_le_w0 (s : ℝ) : 1 - s ^ 2 / 2 ≤ w0 s := by
  unfold w0; linarith [add_one_le_exp (-(s ^ 2 / 2))]

end initial



end

end Papers.turan_poisson_insertion
