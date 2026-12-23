/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Loss

/-!
# Triple patterns: codegrees and the Palm law (notation of Sections 5 and 8)

For a triple pattern (`ℓ = 2`) we write `W(a,b,c) = Wt W a b c ∈ {0,1}`,
`K(a,b) = ∫ W(a,b,c) dc`, `k(a,b) = K(a,b)/h`, the Palm expectation
`E* g(a,b) = p⁻¹ ∫∫∫ W(a,b,c) g(a,b)`, and `Λ = E* k(a,b)`.

Main results:
* `tint_two`: a tuple integral over two labels is a double sum;
* `one_sub_LF`: `1 - L(t) = E* Z_t(a,b)` for `ℓ = 2`;
* `regular_sum`: regularity in the form `∫∫ W(c,a,b) da db = p`.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ)

/-- `W(a,b,c) ∈ {0,1}` for a triple pattern. -/
@[expose] noncomputable def Wt (a b c : X) : ℝ := Wi W (unit a + unit b + unit c)

/-- The pair codegree `K(a,b) = ∫ W(a,b,c) dc`. -/
@[expose] noncomputable def Kt (a b : X) : ℝ := ∑ c, x c * Wt W a b c

/-- The normalized pair codegree `k(a,b) = K(a,b)/h`. -/
@[expose] noncomputable def kt (a b : X) : ℝ := Kt W x a b / h

/-- The Palm expectation `E* g(a,b)` of a function of the first two coordinates. -/
@[expose] noncomputable def Estar (g : X → X → ℝ) : ℝ :=
  (∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c * g a b) / pmass 2 W x

/-- The untruncated mean normalized codegree `Λ = E* k(a,b)`. -/
@[expose] noncomputable def Lam : ℝ := Estar W x (kt W x h)

variable {W x h}

omit [Fintype X] in
theorem Wt_nonneg (a b c : X) : 0 ≤ Wt W a b c := Wi_nonneg _

omit [Fintype X] in
theorem Wt_le_one (a b c : X) : Wt W a b c ≤ 1 := Wi_le_one _

omit [Fintype X] in
theorem Wt_swap12 (a b c : X) : Wt W a b c = Wt W b a c := by
  unfold Wt; rw [add_comm (unit a)]

omit [Fintype X] in
theorem Wt_swap23 (a b c : X) : Wt W a b c = Wt W a c b := by
  unfold Wt; rw [add_assoc, add_comm (unit b), ← add_assoc]

omit [Fintype X] in
theorem Wt_rot (a b c : X) : Wt W a b c = Wt W c a b := by
  rw [Wt_swap23, Wt_swap12, Wt_swap23]

omit [Fintype X] in
theorem Wt_cases (a b c : X) : Wt W a b c = 0 ∨ Wt W a b c = 1 := by
  unfold Wt Wi; split_ifs <;> simp

theorem Kt_symm (a b : X) : Kt W x a b = Kt W x b a := by
  unfold Kt; simp_rw [Wt_swap12 a b]

theorem Kt_nonneg (hx : ∀ i, 0 ≤ x i) (a b : X) : 0 ≤ Kt W x a b :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hx c) (Wt_nonneg _ _ _)

omit [Fintype X] in
theorem cnt_two (y : Fin 2 → X) : cnt y = unit (y 0) + unit (y 1) := by
  funext i
  simp only [cnt, Fin.sum_univ_two, Pi.add_apply, unit, Pi.single_apply]
  by_cases h0 : y 0 = i <;> by_cases h1 : y 1 = i
  · simp [h0, h1]
  · have : ¬ i = y 1 := fun e => h1 e.symm
    simp [h0, h1, this]
  · have : ¬ i = y 0 := fun e => h0 e.symm
    simp [h0, h1, this]
  · have : ¬ i = y 0 := fun e => h0 e.symm
    have : ¬ i = y 1 := fun e => h1 e.symm
    simp [*]

omit [Fintype X] in
theorem cnt_three (y : Fin 3 → X) : cnt y = unit (y 0) + unit (y 1) + unit (y 2) := by
  funext i
  simp only [cnt, Fin.sum_univ_three, Pi.add_apply, unit, Pi.single_apply]
  have e : ∀ j : Fin 3, (if y j = i then 1 else 0) = (if i = y j then 1 else 0) := by
    intro j; by_cases hj : y j = i
    · simp [hj]
    · have : ¬ i = y j := fun e => hj e.symm
      simp [hj, this]
  rw [e 0, e 1, e 2]

omit [DecidableEq X] in
theorem sum_fin_two (f : (Fin 2 → X) → ℝ) : ∑ y, f y = ∑ a, ∑ b, f ![a, b] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ => X) _ _ fun y => ?_
  congr 1
  funext i; fin_cases i <;> rfl

omit [DecidableEq X] in
theorem sum_fin_three (f : (Fin 3 → X) → ℝ) :
    ∑ y, f y = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rfl

theorem tint_two (G : (X → ℕ) → ℝ) :
    tint x 2 G = ∑ a, ∑ b, x a * x b * G (unit a + unit b) := by
  unfold tint
  rw [sum_fin_two]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [cnt_two, Fin.prod_univ_two]
  simp

theorem tint_one' (G : (X → ℕ) → ℝ) : tint x 1 G = ∑ c, x c * G (unit c) := tint_one x G

theorem pmass_eq_sum : pmass 2 W x = ∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c := by
  unfold pmass
  rw [sum_fin_three]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [cnt_three, Fin.prod_univ_three]
  have e2 : (![a, b, c] : Fin 3 → X) 2 = c := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e2, Wt, Wi]
  by_cases hW : W (unit a + unit b + unit c) <;> simp [hW]

/-- Regularity (2.2) for triples: `∫∫ W(c,a,b) da db = p` for every `c`. -/
theorem regular_sum (hreg : Regular 2 W x) (c : X) :
    ∑ a, ∑ b, x a * x b * Wt W c a b = pmass 2 W x := by
  rw [← hreg c, sum_fin_two]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [cnt_two, Fin.prod_univ_two, ← Wt_rot]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Wt, Wi]
  by_cases hW : W (unit a + unit b + unit c) <;> simp [hW]

theorem regular_Kt (hreg : Regular 2 W x) (c : X) : ∑ a, x a * Kt W x c a = pmass 2 W x := by
  rw [← regular_sum hreg c]
  unfold Kt
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem Estar_mono (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) {f g : X → X → ℝ}
    (hfg : ∀ a b, f a b ≤ g a b) : Estar W x f ≤ Estar W x g := by
  unfold Estar
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum
    fun c _ => mul_le_mul_of_nonneg_left (hfg a b) ?_
  have := Wt_nonneg (W := W) a b c
  have := hx a; have := hx b; have := hx c
  positivity

/-- For `ℓ = 2`, `1 - L(t) = E* Z_t(a,b)`. -/
theorem one_sub_LF (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) (hp : pmass 2 W x ≠ 0)
    (t : ℝ) :
    1 - LF 2 W x h t = Estar W x (fun a b => ZF 2 W x h t (unit a + unit b)) := by
  have hV := tint_V (ℓ := 2) (W := W) (x := x) hsum hreg
  unfold LF LFk Estar
  have e : tint x 2 (fun c => tint x 1 (fun d => Wi W (c + d)) * (1 - ZF 2 W x h t c))
      = pmass 2 W x - ∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c
          * ZF 2 W x h t (unit a + unit b) := by
    rw [← hV, tint_two, tint_two]
    simp_rw [tint_one']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold Wt; ring
  rw [e]
  field_simp
  ring

end

end Papers.turan_poisson_insertion.S8
