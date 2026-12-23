/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S6Basic
public import Papers.turan_poisson_insertion.S6Resid

/-!
# Lemma 6.1: the adjoint of pair insertion, identity (6.1)

Let `S` be a finite set of lists closed under deletion and `f` a symmetric function of a pair
of labels. In count form the statistic of Lemma 6.1 is

`S(n) = ∑_{a,b} (n)_{e_a+e_b} f(a,b) - 2z ∑_a n_a ∫ f(a,c) G_c(n) dc + z² ∫∫ f(c,e) G_{ce}(n)`,

where `(n)_{e_a+e_b}` counts the ordered pairs of distinct positions with labels `(a, b)`,
`G_c(n) = 1(n + e_c ∈ S)` and `G_{ce}(n) = 1(n + e_c + e_e ∈ S)`. The second difference is
`∂_{ab} F(n) = F(n+a+b) - F(n+a) - F(n+b) + F(n)` on `G_{ab} = 1`, and `0` otherwise.

Main results:
* `adjoint_identity`: `E[S F] = z² ∫∫ f(a,b) E[G_{ab} ∂_{ab} F]` (equation (6.1));
* `expect_Sstat`, `expect_len_Sstat`: `E S = 0` and `E[N S] = 0`.
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (S : Finset (X → ℕ)) (x : X → ℝ) (z : ℝ) (f : X → X → ℝ)

/-- `G_c(n) = 1(n + e_c ∈ S)`. -/
@[expose] noncomputable def G1 (c : X) (n : X → ℕ) : ℝ := if n + unit c ∈ S then 1 else 0

/-- `G_{ce}(n) = 1(n + e_c + e_e ∈ S)`. -/
@[expose] noncomputable def G2 (c e : X) (n : X → ℕ) : ℝ :=
  if n + unit c + unit e ∈ S then 1 else 0

/-- `∑_{i ≠ j} f(y_i, y_j)` over ordered pairs of distinct positions, in count form. -/
@[expose] noncomputable def pairSum (n : X → ℕ) : ℝ :=
  ∑ a, ∑ b, (descProd n (unit a + unit b) : ℝ) * f a b

/-- `∑_i ∫ f(y_i, c) G_c(n) dc`, in count form. -/
@[expose] noncomputable def singleSum (n : X → ℕ) : ℝ :=
  ∑ a, (n a : ℝ) * ∑ c, x c * f a c * G1 S c n

/-- `∫∫ f(c, e) G_{ce}(n) dc de`. -/
@[expose] noncomputable def doubleInt (n : X → ℕ) : ℝ :=
  ∑ c, ∑ e, x c * x e * f c e * G2 S c e n

/-- The statistic `S` of Lemma 6.1. -/
@[expose] noncomputable def Sstat (n : X → ℕ) : ℝ :=
  pairSum f n - 2 * z * singleSum S x f n + z ^ 2 * doubleInt S x f n

/-- `G_{ab} ∂_{ab} F`. -/
@[expose] noncomputable def d2 (F : (X → ℕ) → ℝ) (a b : X) (n : X → ℕ) : ℝ :=
  if n + unit a + unit b ∈ S then
    F (n + unit a + unit b) - F (n + unit a) - F (n + unit b) + F n
  else 0

variable {S x z f}

/-! ### Small facts -/

omit [DecidableEq X] in
theorem expect_sub' (g₁ g₂ : (X → ℕ) → ℝ) :
    expect S x z (fun n => g₁ n - g₂ n) = expect S x z g₁ - expect S x z g₂ := by
  have e : expect S x z (fun n => g₁ n - g₂ n)
      = expect S x z (fun n => 1 * g₁ n + (-1) * g₂ n + 0 * g₂ n) :=
    expect_congr fun n _ => by ring
  rw [e, expect_comb]; ring

omit [DecidableEq X] in
theorem expect_sum2 (g : X → X → (X → ℕ) → ℝ) :
    expect S x z (fun n => ∑ a, ∑ b, g a b n) = ∑ a, ∑ b, expect S x z (g a b) := by
  rw [expect_sum]
  exact Finset.sum_congr rfl fun a _ => expect_sum _ _ _

theorem prod_pow_unit (x : X → ℝ) (a : X) : ∏ i, x i ^ unit a i = x a := by
  simp [unit, Pi.single_apply, pow_ite]

theorem prod_pow_unit2 (x : X → ℝ) (a b : X) :
    ∏ i, x i ^ (unit a + unit b) i = x a * x b := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_unit]

theorem descProd_unit (n : X → ℕ) (a : X) : descProd n (unit a) = n a := by
  unfold descProd
  rw [Finset.prod_eq_single a]
  · simp [unit]
  · intro b _ hb; simp [unit, hb]
  · simp

theorem len_unit2 (a b : X) : len (unit a + unit b) = 2 := by
  rw [len_add, len_unit, len_unit]

section insertion

variable (hS : ∀ n d, n + d ∈ S → n ∈ S)
include hS

/-- Insertion of an ordered pair: `E[(n)_{e_a+e_b} F(n)] = z² x_a x_b E[G_{ab} F(n+a+b)]`. -/
theorem expect_pair (F : (X → ℕ) → ℝ) (a b : X) :
    expect S x z (fun n => (descProd n (unit a + unit b) : ℝ) * F n)
      = z ^ 2 * (x a * x b) *
        expect S x z (fun n => if n + unit a + unit b ∈ S then F (n + unit a + unit b) else 0) := by
  have h := expect_descProd (x := x) hS z (unit a + unit b) (fun m => F (m + (unit a + unit b)))
  rw [len_unit2, prod_pow_unit2] at h
  simp only [← add_assoc] at h
  rw [← h]
  refine expect_congr fun n _ => ?_
  by_cases hd : unit a + unit b ≤ n
  · congr 2
    funext i; have := hd i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
  · simp [descProd_eq_zero hd]

/-- Insertion of one label: `E[n_a g(n)] = z x_a E[G_a g(n+a)]`. -/
theorem expect_one (g : (X → ℕ) → ℝ) (a : X) :
    expect S x z (fun n => (n a : ℝ) * g n)
      = z * x a * expect S x z (fun n => if n + unit a ∈ S then g (n + unit a) else 0) := by
  have h := expect_descProd (x := x) hS z (unit a) (fun m => g (m + unit a))
  rw [len_unit, prod_pow_unit, pow_one] at h
  rw [← h]
  refine expect_congr fun n _ => ?_
  rw [descProd_unit]
  rcases Nat.eq_zero_or_pos (n a) with h0 | hp
  · simp [h0]
  · rw [sub_unit_add_unit n a hp]

/-- **Identity (6.1)**: `E[S F] = z² ∫∫ f(a,b) E[G_{ab} ∂_{ab} F]`. -/
theorem adjoint_identity (hf : ∀ a b, f a b = f b a) (F : (X → ℕ) → ℝ) :
    expect S x z (fun n => Sstat S x z f n * F n)
      = z ^ 2 * ∑ a, ∑ b, x a * x b * f a b * expect S x z (d2 S F a b) := by
  -- the three parts of `S`
  have hP : expect S x z (fun n => pairSum f n * F n)
      = z ^ 2 * ∑ a, ∑ b, x a * x b * f a b *
          expect S x z (fun n => if n + unit a + unit b ∈ S then
            F (n + unit a + unit b) else 0) := by
    have e : expect S x z (fun n => pairSum f n * F n) = expect S x z (fun n => ∑ a, ∑ b,
        f a b * ((descProd n (unit a + unit b) : ℝ) * F n)) :=
      expect_congr fun n _ => by
        unfold pairSum; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    rw [e, expect_sum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [expect_mul_left, expect_pair hS]
    ring
  have hL : expect S x z (fun n => singleSum S x f n * F n)
      = z * ∑ a, ∑ c, x a * x c * f a c *
          expect S x z (fun n => if n + unit a + unit c ∈ S then F (n + unit a) else 0) := by
    have e : expect S x z (fun n => singleSum S x f n * F n) = expect S x z (fun n => ∑ a,
        (n a : ℝ) * ((∑ c, x c * f a c * G1 S c n) * F n)) :=
      expect_congr fun n _ => by
        unfold singleSum; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    rw [e, expect_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [expect_one hS]
    have e2 : expect S x z (fun n => if n + unit a ∈ S then
          (∑ c, x c * f a c * G1 S c (n + unit a)) * F (n + unit a) else 0)
        = expect S x z (fun n => ∑ c, x c * f a c *
            (if n + unit a + unit c ∈ S then F (n + unit a) else 0)) := by
      refine expect_congr fun n _ => ?_
      by_cases ha : n + unit a ∈ S
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold G1; split_ifs <;> ring
      · simp only [ha, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        have : n + unit a + unit c ∉ S := fun hc => ha (hS _ _ hc)
        simp [this]
    rw [e2, expect_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [expect_mul_left]
    ring
  have hT : expect S x z (fun n => doubleInt S x f n * F n)
      = ∑ a, ∑ b, x a * x b * f a b *
          expect S x z (fun n => if n + unit a + unit b ∈ S then F n else 0) := by
    have e : expect S x z (fun n => doubleInt S x f n * F n) = expect S x z (fun n => ∑ a, ∑ b,
        x a * x b * f a b * (if n + unit a + unit b ∈ S then F n else 0)) :=
      expect_congr fun n _ => by
        unfold doubleInt G2; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
    rw [e, expect_sum2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [expect_mul_left]
  -- symmetry of the middle term
  have hsymm : ∑ a, ∑ c, x a * x c * f a c *
        expect S x z (fun n => if n + unit a + unit c ∈ S then F (n + unit a) else 0)
      = ∑ a, ∑ b, x a * x b * f a b *
        expect S x z (fun n => if n + unit a + unit b ∈ S then F (n + unit b) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hf b a]
    congr 1
    · ring
    · refine expect_congr fun n _ => ?_
      rw [add_right_comm]
  have e : expect S x z (fun n => Sstat S x z f n * F n)
      = expect S x z (fun n => 1 * (pairSum f n * F n) + (-2 * z) * (singleSum S x f n * F n)
          + z ^ 2 * (doubleInt S x f n * F n)) :=
    expect_congr fun n _ => by unfold Sstat; ring
  rw [e, expect_comb, hP, hL, hT]
  have hd : ∀ a b, expect S x z (d2 S F a b)
      = expect S x z (fun n => if n + unit a + unit b ∈ S then F (n + unit a + unit b) else 0)
        - expect S x z (fun n => if n + unit a + unit b ∈ S then F (n + unit a) else 0)
        - expect S x z (fun n => if n + unit a + unit b ∈ S then F (n + unit b) else 0)
        + expect S x z (fun n => if n + unit a + unit b ∈ S then F n else 0) := by
    intro a b
    rw [← expect_sub', ← expect_sub', ← expect_add]
    refine expect_congr fun n _ => ?_
    unfold d2; split_ifs <;> ring
  simp_rw [hd]
  have split : ∀ (A B C D : X → X → ℝ), ∑ a, ∑ b, x a * x b * f a b * (A a b - B a b - C a b
      + D a b) = ∑ a, ∑ b, x a * x b * f a b * A a b - ∑ a, ∑ b, x a * x b * f a b * B a b
        - ∑ a, ∑ b, x a * x b * f a b * C a b + ∑ a, ∑ b, x a * x b * f a b * D a b := by
    intro A B C D
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [split, ← hsymm]
  have hmid : ∑ a, ∑ b, x a * x b * f a b *
        expect S x z (fun n => if n + unit a + unit b ∈ S then F (n + unit a) else 0)
      = ∑ a, ∑ c, x a * x c * f a c *
        expect S x z (fun n => if n + unit a + unit c ∈ S then F (n + unit a) else 0) := rfl
  rw [hmid]
  ring

/-- `E S = 0`. -/
theorem expect_Sstat (hf : ∀ a b, f a b = f b a) : expect S x z (Sstat S x z f) = 0 := by
  have h := adjoint_identity (x := x) (z := z) hS hf (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have : ∀ a b, expect S x z (d2 S (fun _ => (1 : ℝ)) a b) = 0 := by
    intro a b
    have e : d2 S (fun _ => (1 : ℝ)) a b = fun _ => 0 := by
      funext n; unfold d2; split_ifs <;> ring
    rw [e]
    unfold expect; simp
  simp [this]

/-- `E[N S] = 0`. -/
theorem expect_len_Sstat (hf : ∀ a b, f a b = f b a) :
    expect S x z (fun n => lenR n * Sstat S x z f n) = 0 := by
  have h := adjoint_identity (x := x) (z := z) hS hf lenR
  have e : expect S x z (fun n => lenR n * Sstat S x z f n)
      = expect S x z (fun n => Sstat S x z f n * lenR n) := expect_congr fun n _ => by ring
  rw [e, h]
  have : ∀ a b, expect S x z (d2 S lenR a b) = 0 := by
    intro a b
    have e : d2 S lenR a b = fun _ => 0 := by
      funext n; unfold d2 lenR
      split_ifs
      · simp only [len_add, len_unit]; push_cast; ring
      · rfl
    rw [e]
    unfold expect; simp
  simp [this]

end insertion

end

end S6

end Papers.turan_poisson_insertion
