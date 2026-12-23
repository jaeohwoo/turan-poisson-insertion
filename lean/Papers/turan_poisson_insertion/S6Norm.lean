/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S6Point
public import Papers.turan_poisson_insertion.S6Real

/-!
# Lemma 6.1: the second-moment bound (6.2)

For a regular triple pattern, `h² = p`, `0 < τ ≤ 1`, `t_η ≤ 1`, `t > 0`, `z = t / h` and the
statistic `S` of Lemma 6.1 built from `f = min(k, τ)`, assuming (5.1) in the form
`Z_{ab} ≤ exp(-t w₀ k(a,b))`, `w₀ = e^{-t²/2}`, we prove (6.2):

`E[S²] ≤ 2 z² h [(1 + 7t²/2) λ + 2 t Q₂ + t³ - Θ_t]`  (`norm_bound`).

The proof applies (6.1) with `F = S`, the pointwise bound `d2_Sstat_le`, the one-point insertion
bound `E ∑_{i∈n} g(y_i) ≤ z ∫ g` and the Palm identities of `S6Basic`.
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {W : (X → ℕ) → Prop} {x : X → ℝ}

/-! ### One-point insertion bounds -/

section lin

variable (hdiag : ∀ i, W (Pi.single i (2 + 1))) {z : ℝ} (hz : 0 ≤ z) (hx0 : ∀ i, 0 ≤ x i)
  (hZ : 0 < partition (lists 2 W) x z)
include hdiag hz hx0 hZ

/-- `E ∑_{i ∈ n} g(y_i) ≤ z ∫ g` for `g ≥ 0`. -/
theorem expect_lin_le (g : X → ℝ) (hg : ∀ e, 0 ≤ g e) :
    expect (lists 2 W) x z (fun n => ∑ e, (n e : ℝ) * g e) ≤ z * ∑ e, x e * g e := by
  have h := expect_insertion (x := x) (lists_down hdiag) z (fun _ e => g e)
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ hz
  calc expect (lists 2 W) x z (fun n => ∑ i, x i * if n + unit i ∈ lists 2 W then g i else 0)
      ≤ expect (lists 2 W) x z (fun _ => ∑ e, x e * g e) :=
        expect_mono hz hx0 hZ fun n _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, hg i]) (hx0 i)
    _ = ∑ e, x e * g e := expect_const _ hZ.ne'

theorem expect_wlin_le (α : X → ℝ) (hα : ∀ c, 0 ≤ α c) (g : X → X → ℝ)
    (hg : ∀ c e, 0 ≤ g c e) :
    expect (lists 2 W) x z (fun n => ∑ c, α c * ∑ e, (n e : ℝ) * g c e)
      ≤ ∑ c, α c * (z * ∑ e, x e * g c e) := by
  rw [expect_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [expect_mul_left]
  exact mul_le_mul_of_nonneg_left (expect_lin_le hdiag hz hx0 hZ _ (hg c)) (hα c)

theorem expect_wlin2_le (α : X → X → ℝ) (hα : ∀ c e, 0 ≤ α c e) (g : X → X → X → ℝ)
    (hg : ∀ c e y, 0 ≤ g c e y) :
    expect (lists 2 W) x z (fun n => ∑ c, ∑ e, α c e * ∑ y, (n y : ℝ) * g c e y)
      ≤ ∑ c, ∑ e, α c e * (z * ∑ y, x y * g c e y) := by
  rw [expect_sum2]
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => ?_
  rw [expect_mul_left]
  exact mul_le_mul_of_nonneg_left (expect_lin_le hdiag hz hx0 hZ _ (hg c e)) (hα c e)

/-- The expectation of the second difference of `S` on `G_{ab}`. -/
theorem expect_d2_le {f : X → X → ℝ} (hf0 : ∀ a b, 0 ≤ f a b) (hf : ∀ a b, f a b = f b a)
    (a b : X) :
    expect (lists 2 W) x z (d2 (lists 2 W) (Sstat (lists 2 W) x z f) a b)
      ≤ 2 * f a b * expect (lists 2 W) x z
          (fun n => if n + unit a + unit b ∈ lists 2 W then 1 else 0)
        + 2 * z * ((∑ c, x c * f a c * Wt W a b c) + z * (∑ c, x c * f a c * K W x b c)
          + (∑ c, x c * f b c * Wt W a b c) + z * (∑ c, x c * f b c * K W x a c)
          + z * ∑ d, x d * ∑ c, x c * f d c * Wt W a b c)
        + z ^ 2 * ((∑ c, ∑ e, x c * x e * f c e * Wt W a c e)
          + z * ∑ c, ∑ e, x c * x e * f c e * (K W x a c + K W x a e)) := by
  set L := lists 2 W
  set c1 := ∑ c, x c * f a c * Wt W a b c
  set c2 := ∑ c, x c * f b c * Wt W a b c
  set c3 := ∑ c, ∑ e, x c * x e * f c e * Wt W a c e
  set P1 : (X → ℕ) → ℝ := fun n => ∑ c, x c * f a c * ∑ e, (n e : ℝ) * Wt W b c e
  set P2 : (X → ℕ) → ℝ := fun n => ∑ c, x c * f b c * ∑ e, (n e : ℝ) * Wt W a c e
  set P3 : (X → ℕ) → ℝ := fun n => ∑ d, (n d : ℝ) * ∑ c, x c * f d c * Wt W a b c
  set P4 : (X → ℕ) → ℝ := fun n =>
    ∑ c, ∑ e, x c * x e * f c e * ∑ y, (n y : ℝ) * (Wt W a c y + Wt W a e y)
  have hWn : ∀ a b c, 0 ≤ Wt W a b c := fun a b c => Wt_nonneg a b c
  have hP1 : ∀ n : X → ℕ, 0 ≤ P1 n := fun n => Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hx0 c) (hf0 a c)) (Finset.sum_nonneg fun e _ =>
      mul_nonneg (Nat.cast_nonneg _) (hWn _ _ _))
  have hP2 : ∀ n : X → ℕ, 0 ≤ P2 n := fun n => Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hx0 c) (hf0 b c)) (Finset.sum_nonneg fun e _ =>
      mul_nonneg (Nat.cast_nonneg _) (hWn _ _ _))
  have hP3 : ∀ n : X → ℕ, 0 ≤ P3 n := fun n => Finset.sum_nonneg fun d _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (hx0 c) (hf0 d c)) (hWn _ _ _))
  have hP4 : ∀ n : X → ℕ, 0 ≤ P4 n := fun n => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (mul_nonneg (hx0 c) (hx0 e))
      (hf0 c e)) (Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (hWn _ _ _) (hWn _ _ _)))
  have hc1 : 0 ≤ c1 := Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hx0 c) (hf0 a c)) (hWn _ _ _)
  have hc2 : 0 ≤ c2 := Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hx0 c) (hf0 b c)) (hWn _ _ _)
  have hc3 : 0 ≤ c3 := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun e _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hx0 c) (hx0 e)) (hf0 c e)) (hWn _ _ _)
  -- the pointwise bound
  have hpt : ∀ n ∈ L, d2 L (Sstat L x z f) a b n
      ≤ 2 * f a b * (if n + unit a + unit b ∈ L then 1 else 0)
        + ((2 * z * c1 + 2 * z * c2 + z ^ 2 * c3) * 1 + 2 * z * P1 n + 2 * z * P2 n
          + 2 * z * P3 n + z ^ 2 * P4 n) := by
    intro n _
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    unfold d2
    split_ifs with hab
    · have := d2_Sstat_le hdiag hz hx0 hf0 hf hab
      unfold Bd at this
      simp only [P1, P2, P3, P4, c1, c2, c3]
      nlinarith
    · have := mul_nonneg hz hc1
      have := mul_nonneg hz hc2
      have := mul_nonneg hz2 hc3
      have := mul_nonneg hz (hP1 n)
      have := mul_nonneg hz (hP2 n)
      have := mul_nonneg hz (hP3 n)
      have := mul_nonneg hz2 (hP4 n)
      nlinarith
  have hE := expect_mono hz hx0 hZ hpt
  rw [expect_add, expect_mul_left, expect_add, expect_add, expect_add, expect_add,
    expect_mul_left, expect_mul_left, expect_mul_left, expect_mul_left, expect_mul_left,
    expect_const 1 hZ.ne'] at hE
  -- the four linear terms
  have hE1 : expect L x z P1 ≤ z * ∑ c, x c * f a c * K W x b c := by
    have := expect_wlin_le hdiag hz hx0 hZ (fun c => x c * f a c)
      (fun c => mul_nonneg (hx0 c) (hf0 a c)) (fun c e => Wt W b c e) (fun c e => hWn _ _ _)
    rw [Finset.mul_sum]
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
    unfold K; ring
  have hE2 : expect L x z P2 ≤ z * ∑ c, x c * f b c * K W x a c := by
    have := expect_wlin_le hdiag hz hx0 hZ (fun c => x c * f b c)
      (fun c => mul_nonneg (hx0 c) (hf0 b c)) (fun c e => Wt W a c e) (fun c e => hWn _ _ _)
    rw [Finset.mul_sum]
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
    unfold K; ring
  have hE3 : expect L x z P3 ≤ z * ∑ d, x d * ∑ c, x c * f d c * Wt W a b c :=
    expect_lin_le hdiag hz hx0 hZ _ fun d => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (hx0 c) (hf0 d c)) (hWn _ _ _)
  have hE4 : expect L x z P4 ≤ z * ∑ c, ∑ e, x c * x e * f c e * (K W x a c + K W x a e) := by
    have := expect_wlin2_le hdiag hz hx0 hZ (fun c e => x c * x e * f c e)
      (fun c e => mul_nonneg (mul_nonneg (hx0 c) (hx0 e)) (hf0 c e))
      (fun c e y => Wt W a c y + Wt W a e y) (fun c e y => add_nonneg (hWn _ _ _) (hWn _ _ _))
    rw [Finset.mul_sum]
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold K
    rw [← Finset.sum_add_distrib]
    simp only [mul_add]
    ring
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz)
  have := mul_le_mul_of_nonneg_left hE2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz)
  have := mul_le_mul_of_nonneg_left hE3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz)
  have := mul_le_mul_of_nonneg_left hE4 hz2
  simp only [c1, c2, c3] at hE ⊢
  linarith

/-- `E[S²] ≤ z² ∫∫ f(a,b) · (bound of `expect_d2_le`)`. -/
theorem expect_Ssq_le {f : X → X → ℝ} (hf0 : ∀ a b, 0 ≤ f a b) (hf : ∀ a b, f a b = f b a) :
    expect (lists 2 W) x z (fun n => Sstat (lists 2 W) x z f n ^ 2)
      ≤ z ^ 2 * ∑ a, ∑ b, x a * x b * f a b * (2 * f a b * expect (lists 2 W) x z
          (fun n => if n + unit a + unit b ∈ lists 2 W then 1 else 0)
        + 2 * z * ((∑ c, x c * f a c * Wt W a b c) + z * (∑ c, x c * f a c * K W x b c)
          + (∑ c, x c * f b c * Wt W a b c) + z * (∑ c, x c * f b c * K W x a c)
          + z * ∑ d, x d * ∑ c, x c * f d c * Wt W a b c)
        + z ^ 2 * ((∑ c, ∑ e, x c * x e * f c e * Wt W a c e)
          + z * ∑ c, ∑ e, x c * x e * f c e * (K W x a c + K W x a e))) := by
  have e : expect (lists 2 W) x z (fun n => Sstat (lists 2 W) x z f n ^ 2)
      = expect (lists 2 W) x z (fun n => Sstat (lists 2 W) x z f n
          * Sstat (lists 2 W) x z f n) := expect_congr fun n _ => by ring
  rw [e, adjoint_identity (lists_down_add hdiag) hf]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (expect_d2_le hdiag hz hx0 hZ hf0 hf a b)
      (mul_nonneg (mul_nonneg (hx0 a) (hx0 b)) (hf0 a b))) (sq_nonneg z)

end lin

/-! ### The Palm sums -/

section palmsums

variable {h τ : ℝ} (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x)
  (hh : 0 < h) (hp : h ^ 2 = pmass 2 W x) (hτ : 0 < τ)
include hx0 hreg hh hp hτ

omit hx0 hreg hτ in
theorem pmass_pos' : 0 < pmass 2 W x := by rw [← hp]; positivity

omit hτ in
/-- `∫ f(d, c) dd ≤ h`. -/
theorem ff_col_le (c : X) : ∑ d, x d * ff W x h τ d c ≤ h := by
  calc ∑ d, x d * ff W x h τ d c ≤ ∑ d, x d * kk W x h d c :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ff_le_kk d c) (hx0 d)
    _ = (∑ d, x d * K W x d c) / h := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d _ => ?_; unfold kk; ring
    _ = h := by rw [regular_two' hreg, ← hp]; field_simp

omit hτ in
/-- `∫ f(a, b) db ≤ h`. -/
theorem ff_row_le (a : X) : ∑ b, x b * ff W x h τ a b ≤ h := by
  simp_rw [ff_symm a]; exact ff_col_le hx0 hreg hh hp a

omit hreg hp in
theorem ff_zero_of_kk {a b : X} (hk : kk W x h a b = 0) : ff W x h τ a b = 0 :=
  le_antisymm (hk ▸ ff_le_kk a b) (ff_nonneg hx0 hh hτ.le a b)

omit hreg in
/-- `∫∫ f² = h (λ - E* δ / 3)`. -/
theorem sum_ff_sq :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b ^ 2
      = h * (lam W x h τ - palm W x (delta W x h τ) / 3) := by
  rw [sum_pair_eq_palm hh hp _ fun a b hk => by rw [ff_zero_of_kk hx0 hh hτ hk]; ring]
  have e : palm W x (fun a b _ => ff W x h τ a b ^ 2 / kk W x h a b)
      = palm W x (fun a b _ => ff W x h τ a b - dpair W x h τ a b) := by
    refine palm_congr fun a b c => ?_
    unfold dpair; ring
  rw [e, palm_pair_three _ (fun a b => by rw [ff_symm, dpair_symm]), lam_eq]
  have e2 : palm W x (fun a b c => ff W x h τ a b - dpair W x h τ a b
        + (ff W x h τ a c - dpair W x h τ a c) + (ff W x h τ b c - dpair W x h τ b c))
      = palm W x (Ysum W x h τ) + (-1) * palm W x (delta W x h τ) := by
    rw [← palm_smul, ← palm_add]
    refine palm_congr fun a b c => ?_
    unfold Ysum delta; ring
  rw [e2]; ring

omit hreg in
/-- `∫∫ f³ = h E*[∑ fᵢ² - τ δ] / 3`. -/
theorem sum_ff_cube :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b ^ 3
      = h * (palm W x (fun a b c => sumsq W x h τ a b c - τ * delta W x h τ a b c) / 3) := by
  rw [sum_pair_eq_palm hh hp _ fun a b hk => by rw [ff_zero_of_kk hx0 hh hτ hk]; ring]
  have e : palm W x (fun a b _ => ff W x h τ a b ^ 3 / kk W x h a b)
      = palm W x (fun a b _ => ff W x h τ a b ^ 2 - τ * dpair W x h τ a b) :=
    palm_congr fun a b c => ff_cube_div hτ (kk_nonneg hx0 hh a b)
  rw [e, palm_pair_three _ (fun a b => by rw [ff_symm, dpair_symm])]
  congr 2
  refine palm_congr fun a b c => ?_
  unfold sumsq delta; ring

omit hx0 hreg hτ in
theorem sum_triple_ff :
    ∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c * ff W x h τ a b
      = h ^ 2 * lam W x h τ := by
  rw [sum_triple_eq_palm (pmass_pos' hh hp), ← hp]; rfl

omit hx0 hreg hτ in
/-- `T₂ = ∫∫∫ f(a,b) f(a,c) W(a,b,c) = h² Q₂`. -/
theorem T2_eq :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, x c * ff W x h τ a c * Wt W a b c
      = h ^ 2 * Q2 W x h τ := by
  have e : ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, x c * ff W x h τ a c * Wt W a b c
      = ∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c * (ff W x h τ a b * ff W x h τ a c) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e, sum_triple_eq_palm (pmass_pos' hh hp), ← hp]
  congr 1
  unfold Q2
  have h1 : palm W x (fun a b c => ff W x h τ a b * ff W x h τ b c)
      = palm W x (fun a b c => ff W x h τ a b * ff W x h τ a c) := by
    rw [palm_swap12]; refine palm_congr fun a b c => ?_; rw [ff_symm b a]
  have h2 : palm W x (fun a b c => ff W x h τ a c * ff W x h τ b c)
      = palm W x (fun a b c => ff W x h τ a b * ff W x h τ a c) := by
    rw [palm_swap13]; refine palm_congr fun a b c => ?_; rw [ff_symm c a, ff_symm b a]; ring
  rw [palm_add, palm_add, h1, h2]
  ring

omit hx0 hreg hτ in
theorem T2'_eq :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, x c * ff W x h τ b c * Wt W a b c
      = h ^ 2 * Q2 W x h τ := by
  rw [← T2_eq hh hp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ff_symm b a]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun c _ => ?_; rw [Wt_swap12]

omit hh hτ in
/-- `T₃ = ∫∫∫ f(a,b) f(a,c) K(b,c) ≤ p ∫∫ f²`. -/
theorem T3_le :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, x c * ff W x h τ a c * K W x b c
      ≤ h ^ 2 * ∑ a, ∑ b, x a * x b * ff W x h τ a b ^ 2 := by
  have hK := K_nonneg (W := W) hx0
  have step : ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, x c * ff W x h τ a c * K W x b c
      ≤ ∑ a, ∑ b, ∑ c, x a * x b * x c * K W x b c *
          ((ff W x h τ a b ^ 2 + ff W x h τ a c ^ 2) / 2) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have hw : 0 ≤ x a * x b * x c * K W x b c :=
      mul_nonneg (mul_nonneg (mul_nonneg (hx0 a) (hx0 b)) (hx0 c)) (hK b c)
    have := mul_le_mul_of_nonneg_left
      (two_mul_le_add_sq (ff W x h τ a b) (ff W x h τ a c)) hw
    nlinarith
  refine step.trans (le_of_eq ?_)
  have e1 : ∀ a b, ∑ c, x a * x b * x c * K W x b c *
      ((ff W x h τ a b ^ 2 + ff W x h τ a c ^ 2) / 2)
      = (x a * x b * ff W x h τ a b ^ 2) * (∑ c, x c * K W x b c) / 2
        + x a * x b * (∑ c, x c * ff W x h τ a c ^ 2 * K W x b c) / 2 := by
    intro a b
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp_rw [e1, regular_two hreg, Finset.sum_add_distrib]
  have e2 : ∑ a, ∑ b, x a * x b * (∑ c, x c * ff W x h τ a c ^ 2 * K W x b c) / 2
      = ∑ a, ∑ c, x a * x c * ff W x h τ a c ^ 2 * (∑ b, x b * K W x b c) / 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e2]
  simp_rw [regular_two' hreg, ← hp]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

omit hx0 hreg hh hp hτ in
theorem T3'_eq :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, x c * ff W x h τ b c * K W x a c
      = ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, x c * ff W x h τ a c * K W x b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ff_symm b a]
  ring

/-- `T₄ = ∫∫ f(a,b) ∫ x_d ∫ f(d,c) W(a,b,c) ≤ h · h² λ`. -/
theorem T4_le :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ d, x d * ∑ c, x c * ff W x h τ d c * Wt W a b c
      ≤ h * (h ^ 2 * lam W x h τ) := by
  rw [← sum_triple_ff hh hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have e : ∑ d, x d * ∑ c, x c * ff W x h τ d c * Wt W a b c
      = ∑ c, x c * Wt W a b c * ∑ d, x d * ff W x h τ d c := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hw : 0 ≤ x a * x b * ff W x h τ a b * (x c * Wt W a b c) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hx0 a) (hx0 b)) (ff_nonneg hx0 hh hτ.le a b))
      (mul_nonneg (hx0 c) (Wt_nonneg a b c))
  have := mul_le_mul_of_nonneg_left (ff_col_le hx0 hreg hh hp (τ := τ) c) hw
  nlinarith

/-- `T₅ = ∫∫ f(a,b) ∫∫ f(c,e) W(a,c,e) ≤ h · h² λ`. -/
theorem T5_le :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b * ∑ c, ∑ e, x c * x e * ff W x h τ c e * Wt W a c e
      ≤ h * (h ^ 2 * lam W x h τ) := by
  have hlam : ∑ a, ∑ c, ∑ e, x a * x c * x e * Wt W a c e * ff W x h τ c e
      = h ^ 2 * lam W x h τ := by
    rw [sum_triple_eq_palm (pmass_pos' hh hp), ← hp]
    congr 1
    unfold lam
    rw [palm_swap13]
    refine palm_congr fun a b c => ?_
    exact ff_symm b a
  rw [← hlam, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hin : 0 ≤ ∑ c, ∑ e, x c * x e * ff W x h τ c e * Wt W a c e :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hx0 c) (hx0 e)) (ff_nonneg hx0 hh hτ.le c e))
        (Wt_nonneg _ _ _)
  have e : ∑ b, x a * x b * ff W x h τ a b * ∑ c, ∑ e, x c * x e * ff W x h τ c e * Wt W a c e
      = x a * (∑ b, x b * ff W x h τ a b) * ∑ c, ∑ e, x c * x e * ff W x h τ c e * Wt W a c e := by
    rw [Finset.mul_sum (a := x a), Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have e2 : h * ∑ c, ∑ e, x a * x c * x e * Wt W a c e * ff W x h τ c e
      = x a * h * ∑ c, ∑ e, x c * x e * ff W x h τ c e * Wt W a c e := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [e, e2]
  have := ff_row_le hx0 hreg hh hp (τ := τ) a
  have := mul_le_mul_of_nonneg_left this (hx0 a)
  exact mul_le_mul_of_nonneg_right this hin

/-- `T₆ = ∫∫ f(a,b) ∫∫ f(c,e) (K(a,c) + K(a,e)) ≤ 2 h² p`. -/
theorem T6_le (hsum : ∑ i, x i = 1) :
    ∑ a, ∑ b, x a * x b * ff W x h τ a b *
        ∑ c, ∑ e, x c * x e * ff W x h τ c e * (K W x a c + K W x a e)
      ≤ 2 * h ^ 2 * h ^ 2 := by
  have hK := K_nonneg (W := W) hx0
  have hin : ∀ a, ∑ c, ∑ e, x c * x e * ff W x h τ c e * (K W x a c + K W x a e)
      ≤ 2 * h * h ^ 2 := by
    intro a
    have e : ∑ c, ∑ e, x c * x e * ff W x h τ c e * (K W x a c + K W x a e)
        = ∑ c, x c * K W x a c * (∑ e, x e * ff W x h τ c e)
          + ∑ e, x e * K W x a e * (∑ c, x c * ff W x h τ c e) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_; ring
    rw [e]
    have h1 : ∑ c, x c * K W x a c * (∑ e, x e * ff W x h τ c e) ≤ h * h ^ 2 := by
      calc ∑ c, x c * K W x a c * (∑ e, x e * ff W x h τ c e)
          ≤ ∑ c, x c * K W x a c * h := Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (ff_row_le hx0 hreg hh hp c)
              (mul_nonneg (hx0 c) (hK a c))
        _ = h * h ^ 2 := by
            rw [← Finset.sum_mul, regular_two hreg, ← hp]; ring
    have h2 : ∑ e, x e * K W x a e * (∑ c, x c * ff W x h τ c e) ≤ h * h ^ 2 := by
      calc ∑ e, x e * K W x a e * (∑ c, x c * ff W x h τ c e)
          ≤ ∑ e, x e * K W x a e * h := Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (ff_col_le hx0 hreg hh hp e)
              (mul_nonneg (hx0 e) (hK a e))
        _ = h * h ^ 2 := by
            rw [← Finset.sum_mul, regular_two hreg, ← hp]; ring
    linarith
  have hin0 : ∀ a, 0 ≤ ∑ c, ∑ e, x c * x e * ff W x h τ c e * (K W x a c + K W x a e) :=
    fun a => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hx0 c) (hx0 e)) (ff_nonneg hx0 hh hτ.le c e))
        (add_nonneg (hK a c) (hK a e))
  calc ∑ a, ∑ b, x a * x b * ff W x h τ a b *
        ∑ c, ∑ e, x c * x e * ff W x h τ c e * (K W x a c + K W x a e)
      = ∑ a, x a * (∑ b, x b * ff W x h τ a b) *
          ∑ c, ∑ e, x c * x e * ff W x h τ c e * (K W x a c + K W x a e) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum (a := x a), Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ ∑ a, x a * h * (2 * h * h ^ 2) := Finset.sum_le_sum fun a _ =>
        mul_le_mul (mul_le_mul_of_nonneg_left (ff_row_le hx0 hreg hh hp a) (hx0 a))
          (hin a) (hin0 a) (mul_nonneg (hx0 a) hh.le)
    _ = 2 * h ^ 2 * h ^ 2 := by rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]; ring

end palmsums

/-! ### Equation (6.2) -/

/-- **Equation (6.2).** Assume (5.1) in the form `Z_{ab} ≤ exp(-t w₀ k(a,b))`,
`w₀ = e^{-t²/2}`. Then
`E[S²] ≤ 2 z² h [(1 + 7t²/2) λ + 2 t Q₂ + t³ - Θ_t]`. -/
theorem norm_bound (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) {h τ tη t : ℝ} (hh : 0 < h)
    (hp : h ^ 2 = pmass 2 W x) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (htη1 : tη ≤ 1) (ht : 0 < t)
    (hZab : ∀ a b, ZF 2 W x h t (unit a + unit b)
      ≤ Real.exp (-(t * Real.exp (-(t ^ 2) / 2) * kk W x h a b))) :
    expect (lists 2 W) x (t / h) (fun n => Sstat (lists 2 W) x (t / h) (ff W x h τ) n ^ 2)
      ≤ 2 * (t / h) ^ 2 * h * ((1 + 7 * t ^ 2 / 2) * lam W x h τ + 2 * t * Q2 W x h τ + t ^ 3
        - Theta W x h τ tη t) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set z := t / h with hzdef
  have hz : 0 ≤ z := (div_pos ht hh).le
  have hZ : 0 < partition (lists 2 W) x z := partition_lists_pos hdiag hx hh ht
  have hf0 : ∀ a b, 0 ≤ ff W x h τ a b := ff_nonneg hx0 hh hτ.le
  have hE := expect_Ssq_le hdiag hz hx0 hZ hf0 ff_symm
  set f := ff W x h τ
  -- the six sums
  set T1 := ∑ a, ∑ b, x a * x b * f a b * (f a b * expect (lists 2 W) x z
    (fun n => if n + unit a + unit b ∈ lists 2 W then 1 else 0))
  set T2 := ∑ a, ∑ b, x a * x b * f a b * ∑ c, x c * f a c * Wt W a b c
  set T2' := ∑ a, ∑ b, x a * x b * f a b * ∑ c, x c * f b c * Wt W a b c
  set T3 := ∑ a, ∑ b, x a * x b * f a b * ∑ c, x c * f a c * K W x b c
  set T3' := ∑ a, ∑ b, x a * x b * f a b * ∑ c, x c * f b c * K W x a c
  set T4 := ∑ a, ∑ b, x a * x b * f a b * ∑ d, x d * ∑ c, x c * f d c * Wt W a b c
  set T5 := ∑ a, ∑ b, x a * x b * f a b * ∑ c, ∑ e, x c * x e * f c e * Wt W a c e
  set T6 := ∑ a, ∑ b, x a * x b * f a b *
    ∑ c, ∑ e, x c * x e * f c e * (K W x a c + K W x a e)
  have hsplit : ∑ a, ∑ b, x a * x b * f a b * (2 * f a b * expect (lists 2 W) x z
          (fun n => if n + unit a + unit b ∈ lists 2 W then 1 else 0)
        + 2 * z * ((∑ c, x c * f a c * Wt W a b c) + z * (∑ c, x c * f a c * K W x b c)
          + (∑ c, x c * f b c * Wt W a b c) + z * (∑ c, x c * f b c * K W x a c)
          + z * ∑ d, x d * ∑ c, x c * f d c * Wt W a b c)
        + z ^ 2 * ((∑ c, ∑ e, x c * x e * f c e * Wt W a c e)
          + z * ∑ c, ∑ e, x c * x e * f c e * (K W x a c + K W x a e)))
      = 2 * T1 + 2 * z * T2 + 2 * z * z * T3 + 2 * z * T2' + 2 * z * z * T3'
        + 2 * z * z * T4 + z ^ 2 * T5 + z ^ 2 * z * T6 := by
    have hpt : ∀ a b, x a * x b * f a b * (2 * f a b * expect (lists 2 W) x z
          (fun n => if n + unit a + unit b ∈ lists 2 W then 1 else 0)
        + 2 * z * ((∑ c, x c * f a c * Wt W a b c) + z * (∑ c, x c * f a c * K W x b c)
          + (∑ c, x c * f b c * Wt W a b c) + z * (∑ c, x c * f b c * K W x a c)
          + z * ∑ d, x d * ∑ c, x c * f d c * Wt W a b c)
        + z ^ 2 * ((∑ c, ∑ e, x c * x e * f c e * Wt W a c e)
          + z * ∑ c, ∑ e, x c * x e * f c e * (K W x a c + K W x a e)))
        = 2 * (x a * x b * f a b * (f a b * expect (lists 2 W) x z
            (fun n => if n + unit a + unit b ∈ lists 2 W then 1 else 0)))
          + 2 * z * (x a * x b * f a b * ∑ c, x c * f a c * Wt W a b c)
          + 2 * z * z * (x a * x b * f a b * ∑ c, x c * f a c * K W x b c)
          + 2 * z * (x a * x b * f a b * ∑ c, x c * f b c * Wt W a b c)
          + 2 * z * z * (x a * x b * f a b * ∑ c, x c * f b c * K W x a c)
          + 2 * z * z * (x a * x b * f a b * ∑ d, x d * ∑ c, x c * f d c * Wt W a b c)
          + z ^ 2 * (x a * x b * f a b * ∑ c, ∑ e, x c * x e * f c e * Wt W a c e)
          + z ^ 2 * z * (x a * x b * f a b *
              ∑ c, ∑ e, x c * x e * f c e * (K W x a c + K W x a e)) := by
      intro a b; ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hsplit] at hE
  -- bounds on the six sums
  have hT1 : T1 ≤ h * (lam W x h τ - palm W x (delta W x h τ) / 3
      - vt τ tη t * (palm W x (fun a b c => sumsq W x h τ a b c - τ * delta W x h τ a b c) / 3))
      := by
    calc T1 ≤ ∑ a, ∑ b, x a * x b * (f a b ^ 2 - vt τ tη t * f a b ^ 3) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hZ' := Z_le_one_sub (τ := τ) (tη := tη) ht hτ hτ1 htη1 (kk_nonneg hx0 hh a b)
            (hZab a b)
          have e : ZF 2 W x h t (unit a + unit b) = expect (lists 2 W) x z
              (fun n => if n + unit a + unit b ∈ lists 2 W then 1 else 0) := by
            unfold ZF; simp only [add_assoc]; rfl
          rw [e] at hZ'
          have hw : 0 ≤ x a * x b * f a b ^ 2 :=
            mul_nonneg (mul_nonneg (hx0 a) (hx0 b)) (sq_nonneg _)
          have := mul_le_mul_of_nonneg_left hZ' hw
          change x a * x b * f a b * (f a b * _) ≤ _
          have hfe : f a b = min (kk W x h a b) τ := rfl
          rw [← hfe] at this
          nlinarith
      _ = ∑ a, ∑ b, x a * x b * f a b ^ 2 - vt τ tη t * ∑ a, ∑ b, x a * x b * f a b ^ 3 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = _ := by
          rw [sum_ff_sq hx0 hh hp hτ, sum_ff_cube hx0 hh hp hτ]; ring
  have hT2 : T2 = h ^ 2 * Q2 W x h τ := T2_eq hh hp
  have hT2' : T2' = h ^ 2 * Q2 W x h τ := T2'_eq hh hp
  have hT3 : T3 ≤ h ^ 2 * (h * (lam W x h τ - palm W x (delta W x h τ) / 3)) := by
    rw [← sum_ff_sq hx0 hh hp hτ]; exact T3_le hx0 hreg hp
  have hT3' : T3' = T3 := T3'_eq
  have hT4 : T4 ≤ h * (h ^ 2 * lam W x h τ) := T4_le hx0 hreg hh hp hτ
  have hT5 : T5 ≤ h * (h ^ 2 * lam W x h τ) := T5_le hx0 hreg hh hp hτ
  have hT6 : T6 ≤ 2 * h ^ 2 * h ^ 2 := T6_le hx0 hreg hh hp hτ hsum
  -- Θ_t
  have hΘ : Theta W x h τ tη t = ((1 + 2 * t ^ 2) * palm W x (delta W x h τ)
      + vt τ tη t * palm W x (fun a b c => sumsq W x h τ a b c - τ * delta W x h τ a b c)) / 3
      := by
    unfold Theta
    rw [palm_add, palm_smul, palm_smul]
  have htz : t = z * h := by rw [hzdef]; field_simp
  rw [hΘ]
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hzz : 0 ≤ 2 * z * z := by positivity
  have hz3 : 0 ≤ z ^ 2 * z := by positivity
  have k1 := mul_le_mul_of_nonneg_left hT1 (by norm_num : (0 : ℝ) ≤ 2)
  have k3 := mul_le_mul_of_nonneg_left hT3 hzz
  have k4 := mul_le_mul_of_nonneg_left hT4 hzz
  have k5 := mul_le_mul_of_nonneg_left hT5 hz2
  have k6 := mul_le_mul_of_nonneg_left hT6 hz3
  rw [hT3'] at hE
  rw [hT2, hT2'] at hE
  have hbig : 2 * T1 + 2 * z * (h ^ 2 * Q2 W x h τ) + 2 * z * z * T3
        + 2 * z * (h ^ 2 * Q2 W x h τ) + 2 * z * z * T3 + 2 * z * z * T4 + z ^ 2 * T5
        + z ^ 2 * z * T6
      ≤ 2 * h * ((1 + 7 * t ^ 2 / 2) * lam W x h τ + 2 * t * Q2 W x h τ + t ^ 3
        - ((1 + 2 * t ^ 2) * palm W x (delta W x h τ)
          + vt τ tη t * palm W x (fun a b c => sumsq W x h τ a b c
            - τ * delta W x h τ a b c)) / 3) := by
    generalize vt τ tη t = v at k1 ⊢
    rw [htz]
    linarith
  calc _ ≤ _ := hE
    _ ≤ z ^ 2 * (2 * h * ((1 + 7 * t ^ 2 / 2) * lam W x h τ + 2 * t * Q2 W x h τ + t ^ 3
        - ((1 + 2 * t ^ 2) * palm W x (delta W x h τ)
          + vt τ tη t * palm W x (fun a b c => sumsq W x h τ a b c
            - τ * delta W x h τ a b c)) / 3)) := mul_le_mul_of_nonneg_left hbig hz2
    _ = _ := by ring

end

end S6

end Papers.turan_poisson_insertion
