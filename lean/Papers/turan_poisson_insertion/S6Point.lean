/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S6Comb

/-!
# Section 6: the pointwise bound on `∂_{ab} S` and its expectation

For `S = lists 2 W`, a nonnegative symmetric `f` and `z ≥ 0`, on `G_{ab} = 1`

`∂_{ab} S ≤ 2 f(a,b) + 2z (∫ f(a,c) W(a,b,c) + ∫ f(a,c) ∑_{i∈n} W(b,c,y_i)
  + ∫ f(b,c) W(a,b,c) + ∫ f(b,c) ∑_{i∈n} W(a,c,y_i) + ∑_{i∈n} ∫ f(y_i,c) W(a,b,c))
  + z² ∫∫ f(c,e) (W(a,c,e) + ∑_{i∈n} [W(a,c,y_i) + W(a,e,y_i)])`

(`d2_Sstat_le`), which collects (i)–(iv) of the proof of (6.2). Taking expectations with the
one-point insertion bound `E ∑_{i∈n} g(y_i) ≤ z ∫ g` (`expect_lin_le`) gives `expect_d2_le`.
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {W : (X → ℕ) → Prop} {x : X → ℝ} {z : ℝ} {f : X → X → ℝ}

/-- The pointwise upper bound for `∂_{ab} S` on `G_{ab} = 1`. -/
@[expose] noncomputable def Bd (W : (X → ℕ) → Prop) (x : X → ℝ) (z : ℝ) (f : X → X → ℝ)
    (n : X → ℕ) (a b : X) : ℝ :=
  2 * f a b
    + 2 * z * ((∑ c, x c * f a c * Wt W a b c)
      + (∑ c, x c * f a c * ∑ e, (n e : ℝ) * Wt W b c e)
      + (∑ c, x c * f b c * Wt W a b c)
      + (∑ c, x c * f b c * ∑ e, (n e : ℝ) * Wt W a c e)
      + (∑ d, (n d : ℝ) * ∑ c, x c * f d c * Wt W a b c))
    + z ^ 2 * ((∑ c, ∑ e, x c * x e * f c e * Wt W a c e)
      + ∑ c, ∑ e, x c * x e * f c e * ∑ y, (n y : ℝ) * (Wt W a c y + Wt W a e y))

theorem sum_cast_add_unit (m : X → ℕ) (a : X) (g : X → ℝ) :
    ∑ d, (((m + unit a) d : ℕ) : ℝ) * g d = ∑ d, (m d : ℝ) * g d + g a := by
  simp only [cast_add_unit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `φ_m(d) = ∫ f(d,c) G_c(m) dc`. -/
@[expose] noncomputable def phi (S : Finset (X → ℕ)) (x : X → ℝ) (f : X → X → ℝ)
    (m : X → ℕ) (d : X) : ℝ := ∑ c, x c * f d c * G1 S c m

theorem singleSum_add_unit (S : Finset (X → ℕ)) (m : X → ℕ) (a : X) :
    singleSum S x f (m + unit a)
      = ∑ d, (m d : ℝ) * phi S x f (m + unit a) d + phi S x f (m + unit a) a :=
  sum_cast_add_unit m a (phi S x f (m + unit a))

section point

variable (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i)
  (hf0 : ∀ a b, 0 ≤ f a b)
include hdiag hz hx hf0

/-- **The pointwise bound** `∂_{ab} S ≤ Bd` on `G_{ab} = 1`: items (i)–(iv). -/
theorem d2_Sstat_le (hf : ∀ a b, f a b = f b a) {n : X → ℕ} {a b : X}
    (hab : n + unit a + unit b ∈ lists 2 W) :
    Sstat (lists 2 W) x z f (n + unit a + unit b) - Sstat (lists 2 W) x z f (n + unit a)
      - Sstat (lists 2 W) x z f (n + unit b) + Sstat (lists 2 W) x z f n
      ≤ Bd W x z f n a b := by
  set L := lists 2 W
  have hba : n + unit b + unit a ∈ L := by rw [add_right_comm]; exact hab
  have ha : n + unit a ∈ L := lists_down hdiag _ b hab
  -- (i)
  have hP := d2_pairSum f n a b
  -- (ii), (iii)
  have hL : singleSum L x f (n + unit a) + singleSum L x f (n + unit b)
      - singleSum L x f (n + unit a + unit b) - singleSum L x f n
      ≤ (∑ c, x c * f a c * Wt W a b c)
        + (∑ c, x c * f a c * ∑ e, (n e : ℝ) * Wt W b c e)
        + (∑ c, x c * f b c * Wt W a b c)
        + (∑ c, x c * f b c * ∑ e, (n e : ℝ) * Wt W a c e)
        + (∑ d, (n d : ℝ) * ∑ c, x c * f d c * Wt W a b c) := by
    rw [singleSum_add_unit, singleSum_add_unit, singleSum_add_unit, sum_cast_add_unit]
    have h1 : ∑ d, (n d : ℝ) * (phi L x f (n + unit a) d + phi L x f (n + unit b) d
          - phi L x f (n + unit a + unit b) d - phi L x f n d)
        ≤ ∑ d, (n d : ℝ) * ∑ c, x c * f d c * Wt W a b c := by
      refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      unfold phi
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have := G1_d2_le hdiag hab c
      have hxf := mul_nonneg (hx c) (hf0 d c)
      nlinarith
    have h2 : phi L x f (n + unit a) a - phi L x f (n + unit a + unit b) a
        ≤ (∑ c, x c * f a c * Wt W a b c)
          + (∑ c, x c * f a c * ∑ e, (n e : ℝ) * Wt W b c e) := by
      unfold phi
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have := G1_sub_le hdiag hab c
      have hxf := mul_nonneg (hx c) (hf0 a c)
      nlinarith
    have h3 : phi L x f (n + unit b) b - phi L x f (n + unit a + unit b) b
        ≤ (∑ c, x c * f b c * Wt W a b c)
          + (∑ c, x c * f b c * ∑ e, (n e : ℝ) * Wt W a c e) := by
      unfold phi
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have := G1_sub_le hdiag hba c
      rw [add_right_comm n (unit b) (unit a), Wt_swap12 b a c] at this
      have hxf := mul_nonneg (hx c) (hf0 b c)
      nlinarith
    have e : ∑ d, (n d : ℝ) * phi L x f (n + unit a) d + phi L x f (n + unit a) a
        + (∑ d, (n d : ℝ) * phi L x f (n + unit b) d + phi L x f (n + unit b) b)
        - (∑ d, (n d : ℝ) * phi L x f (n + unit a + unit b) d
            + phi L x f (n + unit a + unit b) a + phi L x f (n + unit a + unit b) b)
        - singleSum L x f n
        = ∑ d, (n d : ℝ) * (phi L x f (n + unit a) d + phi L x f (n + unit b) d
            - phi L x f (n + unit a + unit b) d - phi L x f n d)
          + (phi L x f (n + unit a) a - phi L x f (n + unit a + unit b) a)
          + (phi L x f (n + unit b) b - phi L x f (n + unit a + unit b) b) := by
      have hs : singleSum L x f n = ∑ d, (n d : ℝ) * phi L x f n d := rfl
      rw [hs]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [e]
    linarith
  -- (iv)
  have hT : doubleInt L x f (n + unit a + unit b) - doubleInt L x f (n + unit a)
      - doubleInt L x f (n + unit b) + doubleInt L x f n
      ≤ (∑ c, ∑ e, x c * x e * f c e * Wt W a c e)
        + ∑ c, ∑ e, x c * x e * f c e * ∑ y, (n y : ℝ) * (Wt W a c y + Wt W a e y) := by
    unfold doubleInt
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => ?_
    have h1 := G2_mono hdiag n a b c e
    have h2 := G2_sub_le hdiag ha c e
    have hxf := mul_nonneg (mul_nonneg (hx c) (hx e)) (hf0 c e)
    nlinarith
  unfold Bd Sstat
  rw [hf b a] at hP
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz),
    mul_le_mul_of_nonneg_left hT hz2]

end point

end

end S6

end Papers.turan_poisson_insertion
