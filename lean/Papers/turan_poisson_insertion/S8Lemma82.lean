/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Inter

/-!
# Lemma 8.2: the interpolation identity

`-log w_ℋ(c) = ∫₀¹ -d/dθ log Z(ℋ + c_θ) dθ`. Differentiating the product over pairs of positions
removes the factor of one pair `{i,j}` with `W(c,y_i,y_j) = 1`; shifting the two counts of this
pair out of the list produces `z²/2 W(c,a,b) = α π_c(a,b)`; the rest is `X Y' Q`.

Main result: `lemma_8_2`.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset Set MeasureTheory intervalIntegral Filter Topology

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {W : (X → ℕ) → Prop} {x : X → ℝ} {z : ℝ}

theorem Zh_snoc (ℋ : List (X × ℝ)) (c : X) (θ : ℝ) :
    Zh W x z (ℋ ++ [(c, θ)])
      = ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n * (1 - cl θ) ^ pc W c n := by
  unfold Zh
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Φ_append, Φ_single, mul_assoc]

theorem pc_add_two (v a b : X) (m : X → ℕ) :
    pc W v (m + unit a + unit b) = pc W v m + Lc W v a m + Lc W v b m + Wn W v a b := by
  rw [pc_add_unit, pc_add_unit, Lc_add_unit, Wn_swap23]; ring

theorem Φ_add_two (ℋ : List (X × ℝ)) (a b : X) (m : X → ℕ) :
    Φ W ℋ (m + unit a + unit b) = Φ W ℋ m
      * (ℋ.map fun e => (1 - cl e.2) ^ (Lc W e.1 a m + Lc W e.1 b m)).prod * Apart W ℋ a b := by
  unfold Φ Apart
  rw [← list_prod_map_mul, ← list_prod_map_mul]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [pc_add_two, pow_add, pow_add, pow_add]; ring

theorem Φ_Hab (ℋ : List (X × ℝ)) (c a b : X) (θ : ℝ) (m : X → ℕ) :
    Φ W (ℋ ++ [(c, θ), (a, 1), (b, 1)]) m
      = Φ W ℋ m * (1 - cl θ) ^ pc W c m * (0 : ℝ) ^ pc W a m * (0 : ℝ) ^ pc W b m := by
  unfold Φ
  simp [List.map_append, cl_one]
  ring

theorem Gt_snoc (ℋ : List (X × ℝ)) (c a b : X) (θ : ℝ) (m : X → ℕ) :
    Gt W (ℋ ++ [(c, θ)]) a b m = (0 : ℝ) ^ Lc W a b m
      * (ℋ.map fun e => (1 - cl e.2) ^ (Lc W e.1 a m + Lc W e.1 b m)).prod
      * (1 - cl θ) ^ (Lc W c a m + Lc W c b m) := by
  unfold Gt
  simp [List.map_append]
  ring

section ident

variable (hdiag : ∀ i, W (Pi.single i (2 + 1)))
include hdiag

/-- The pointwise identity behind Lemma 8.2. -/
theorem shift_pt (ℋ : List (X × ℝ)) {c a b : X} {θ : ℝ} (hθ : cl θ = θ) {m : X → ℕ}
    (hm : m ∈ lists 2 W) (hW : W (unit c + unit a + unit b)) :
    (if m + unit a + unit b ∈ lists 2 W then
        Φ W ℋ (m + unit a + unit b) * (1 - θ) ^ (pc W c (m + unit a + unit b) - 1) else 0)
      = Apart W ℋ a b * (Φ W (ℋ ++ [(c, θ), (a, 1), (b, 1)]) m * Gt W (ℋ ++ [(c, θ)]) a b m) := by
  have hWn : Wn W c a b = 1 := by simp [Wn, hW]
  have hpc : pc W c (m + unit a + unit b) - 1 = pc W c m + Lc W c a m + Lc W c b m := by
    rw [pc_add_two, hWn]; omega
  rw [Φ_Hab, Gt_snoc, hθ]
  by_cases hmem : m + unit a + unit b ∈ lists 2 W
  · obtain ⟨h1, h2, h3⟩ := (add_two_mem_iff hdiag hm a b).1 hmem
    simp only [hmem, ↓reduceIte]
    rw [Φ_add_two, hpc, h1, h2, h3]
    simp only [pow_zero, pow_add]
    ring
  · simp only [hmem, ↓reduceIte]
    have : ¬ (pc W a m = 0 ∧ pc W b m = 0 ∧ Lc W a b m = 0) :=
      fun h => hmem ((add_two_mem_iff hdiag hm a b).2 h)
    by_cases h1 : pc W a m = 0
    · by_cases h2 : pc W b m = 0
      · have h3 : Lc W a b m ≠ 0 := fun h3 => this ⟨h1, h2, h3⟩
        rw [zero_pow h3]; ring
      · rw [zero_pow h2]; ring
    · rw [zero_pow h1]; ring

variable (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)
include hx hz

/-- The derivative identity: `-d/dθ Z(ℋ + c_θ) = z²/2 ∑_{a,b} x_a x_b W(c,a,b) [⋯]`. -/
theorem deriv_identity (ℋ : List (X × ℝ)) (c : X) {θ : ℝ} (hθ : cl θ = θ) :
    ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n * ((pc W c n : ℝ) * (1 - θ) ^ (pc W c n - 1))
      = z ^ 2 / 2 * ∑ a, ∑ b, x a * x b * Wt W c a b * (Apart W ℋ a b
          * ∑ m ∈ lists 2 W, wt z x m * Φ W (ℋ ++ [(c, θ), (a, 1), (b, 1)]) m
            * Gt W (ℋ ++ [(c, θ)]) a b m) := by
  set g : (X → ℕ) → ℝ := fun n => Φ W ℋ n * (1 - θ) ^ (pc W c n - 1) with hg
  have hpc : ∀ n, (pc W c n : ℝ)
      = 1 / 2 * ∑ a : X, ∑ b : X, (descProd n (unit a + unit b) : ℝ) * Wt W c a b := by
    intro n; have := two_pc_descProd (W := W) c n; linarith
  have e1 : ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n * ((pc W c n : ℝ) * (1 - θ) ^ (pc W c n - 1))
      = 1 / 2 * ∑ a, ∑ b, Wt W c a b *
          ∑ n ∈ lists 2 W, wt z x n * ((descProd n (unit a + unit b) : ℝ) * g n) := by
    calc ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n * ((pc W c n : ℝ) * (1 - θ) ^ (pc W c n - 1))
        = ∑ n ∈ lists 2 W, ∑ a, ∑ b, 1 / 2 * (Wt W c a b *
            (wt z x n * ((descProd n (unit a + unit b) : ℝ) * g n))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [hpc n]
          simp only [hg, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = ∑ a, ∑ b, ∑ n ∈ lists 2 W, 1 / 2 * (Wt W c a b *
            (wt z x n * ((descProd n (unit a + unit b) : ℝ) * g n))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          simp only [Finset.mul_sum]
  rw [e1]
  simp_rw [sum_descProd_pair hdiag hx hz]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hW : W (unit c + unit a + unit b)
  · have hWt : Wt W c a b = 1 := by simp [Wt, Wi, hW]
    have e2 : ∑ m ∈ lists 2 W, wt z x m * (if m + unit a + unit b ∈ lists 2 W then
        g (m + unit a + unit b) else 0)
        = Apart W ℋ a b * ∑ m ∈ lists 2 W, wt z x m * Φ W (ℋ ++ [(c, θ), (a, 1), (b, 1)]) m
            * Gt W (ℋ ++ [(c, θ)]) a b m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have := shift_pt hdiag ℋ hθ hm hW
      simp only [hg]
      rw [this]; ring
    rw [e2, hWt]; ring
  · have hWt : Wt W c a b = 0 := by simp [Wt, Wi, hW]
    rw [hWt]; ring

end ident

theorem continuous_Zh_snoc (ℋ : List (X × ℝ)) (c : X) :
    Continuous fun θ => Zh W x z (ℋ ++ [(c, θ)]) := by
  simp_rw [Zh_snoc]
  exact continuous_finsetSum _ fun n _ => by fun_prop [continuous_cl]

/-- **Lemma 8.2.** With `α = z² p / 2` (that is `t²/2` for `z = t/h`, `h² = p`),
`-log w_ℋ(c) = α ∫₀¹ ∑_{a,b} π_c(a,b) X Y' Q dθ`. -/
theorem lemma_8_2 (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)
    (hp : pmass 2 W x ≠ 0) (ℋ : List (X × ℝ)) (c : X) :
    -Real.log (wh W x z ℋ c) = z ^ 2 * pmass 2 W x / 2 * ∫ θ in (0 : ℝ)..1,
      ∑ a, ∑ b, πc W x c a b * (wh W x z (ℋ ++ [(c, θ)]) a
        * wh W x z (ℋ ++ [(c, θ), (a, 1)]) b * Qf W x z ℋ c a b θ) := by
  set f : ℝ → ℝ := fun θ => Zh W x z (ℋ ++ [(c, θ)]) with hf
  set g : ℝ → ℝ := fun θ => ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n * (1 - θ) ^ pc W c n with hg
  set g' : ℝ → ℝ := fun θ => ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n
    * (-(pc W c n : ℝ) * (1 - θ) ^ (pc W c n - 1)) with hg'
  have hfpos : ∀ θ, 0 < f θ := fun θ => Zh_pos hdiag hx hz _
  have hfc : Continuous f := continuous_Zh_snoc ℋ c
  have hgd : ∀ θ, HasDerivAt g (g' θ) θ := by
    intro θ
    refine HasDerivAt.fun_sum fun n _ => ?_
    have := (((hasDerivAt_id' θ).const_sub 1).fun_pow (pc W c n)).const_mul (wt z x n * Φ W ℋ n)
    exact this.congr_deriv (by ring)
  have hfg : ∀ θ ∈ Icc (0 : ℝ) 1, f θ = g θ := by
    intro θ hθ
    simp only [hf, hg, Zh_snoc, cl_of_mem hθ.1 hθ.2]
  have hg'c : Continuous g' := continuous_finsetSum _ fun n _ => by fun_prop
  have hFTC : ∫ θ in (0 : ℝ)..1, g' θ / f θ = Real.log (f 1) - Real.log (f 0) := by
    refine integral_eq_sub_of_hasDerivAt_of_le (f := fun θ => Real.log (f θ)) zero_le_one ?_ ?_ ?_
    · exact (hfc.log fun θ => (hfpos θ).ne').continuousOn
    · intro θ hθ
      have heq : f =ᶠ[𝓝 θ] g := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
        fun y hy => hfg y (Ioo_subset_Icc_self hy)
      exact ((hgd θ).congr_of_eventuallyEq heq).log (hfpos θ).ne'
    · exact (hg'c.div hfc fun θ => (hfpos θ).ne').intervalIntegrable _ _
  have hf0 : f 0 = Zh W x z ℋ := by
    simp only [hf, Zh_snoc, cl_of_mem le_rfl zero_le_one, sub_zero, one_pow, mul_one]
    rfl
  have hlog : -Real.log (wh W x z ℋ c) = -∫ θ in (0 : ℝ)..1, g' θ / f θ := by
    rw [hFTC, hf0]
    unfold wh
    rw [Real.log_div (Zh_pos hdiag hx hz _).ne' (Zh_pos hdiag hx hz _).ne']
  rw [hlog, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le zero_le_one] at hθ
  have hcl := cl_of_mem hθ.1 hθ.2
  have hd := deriv_identity hdiag hx hz ℋ c hcl
  have hneg : -g' θ = ∑ n ∈ lists 2 W, wt z x n * Φ W ℋ n
      * ((pc W c n : ℝ) * (1 - θ) ^ (pc W c n - 1)) := by
    simp only [hg', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_; ring
  rw [← neg_div, hneg, hd]
  have hZ0 := hfpos θ
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 : ℋ ++ [(c, θ)] ++ [(a, 1)] = ℋ ++ [(c, θ), (a, 1)] := by simp
  have e2 : ℋ ++ [(c, θ), (a, 1)] ++ [(b, 1)] = ℋ ++ [(c, θ), (a, 1), (b, 1)] := by simp
  unfold wh Qf πc
  rw [e1, e2]
  have h1 := Zh_pos hdiag hx hz (W := W) (ℋ ++ [(c, θ), (a, 1)])
  have h2 := Zh_pos hdiag hx hz (W := W) (ℋ ++ [(c, θ), (a, 1), (b, 1)])
  simp only [hf] at hZ0 ⊢
  field_simp

end

end Papers.turan_poisson_insertion.S8
