/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Soft

/-!
# Lemma 8.2: interpolating the removal of the pairs in a link

For a history `ℋ`, a label `c`, a strength `θ` and a pair `(a,b)` put `ℋ' = ℋ + c_θ`,
`X = w_{ℋ'}(a)` and `Y' = w_{ℋ'+a₁}(b)`. The factor `Q` (`Qf`) is the product of the penalties of
`ℋ` on the pair `(a,b)` and of the expectation, under the history `ℋ' + a₁ + b₁`, of the
singleton tests `(1 - W(a,b,y_i)) ∏_{(v,s) ∈ ℋ'} (1 - s W(v,a,y_i))(1 - s W(v,b,y_i))`.

Main results:
* `lemma_8_2`: `-log w_ℋ(c) = α ∫₀¹ ∑_{a,b} π_c(a,b) X Y' Q dθ` with `α = z²p/2` and
  `π_c(a,b) = x_a x_b W(c,a,b)/p` the Palm law conditioned on first label `c`;
* `Qf_nonneg`, `Qf_le_one`: `0 ≤ Q ≤ 1`;
* `one_sub_Qf_le`: `1 - Q ≤ ∑_{ℋ} s_v W(v,a,b) + z[K(a,b) + ∑_{ℋ'} s_v (K(v,a) + K(v,b))]`;
  with `z = t/h` this is the bound of the paper, `zK = tk`.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset Set MeasureTheory intervalIntegral

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ) (z : ℝ)

/-- The Palm law of `(a,b)` conditioned on first label `c`: `π_c(a,b) = x_a x_b W(c,a,b)/p`. -/
@[expose] noncomputable def πc (c a b : X) : ℝ := x a * x b * Wt W c a b / pmass 2 W x

/-- The penalties of `ℋ` on the pair `(a,b)`: `∏_{(v,s) ∈ ℋ} (1 - s W(v,a,b))`. -/
@[expose] noncomputable def Apart (ℋ : List (X × ℝ)) (a b : X) : ℝ :=
  (ℋ.map fun e => (1 - cl e.2) ^ Wn W e.1 a b).prod

/-- The singleton tests of a list `n` for the new pair `(a,b)` under the history `ℋ'`. -/
@[expose] noncomputable def Gt (ℋ' : List (X × ℝ)) (a b : X) (n : X → ℕ) : ℝ :=
  (0 : ℝ) ^ Lc W a b n * (ℋ'.map fun e => (1 - cl e.2) ^ (Lc W e.1 a n + Lc W e.1 b n)).prod

/-- `Q`: the penalties of `ℋ` on `(a,b)` times the expectation of the singleton tests under the
history `ℋ + c_θ + a₁ + b₁`. -/
@[expose] noncomputable def Qf (ℋ : List (X × ℝ)) (c a b : X) (θ : ℝ) : ℝ :=
  Apart W ℋ a b * ((∑ n ∈ lists 2 W, wt z x n * Φ W (ℋ ++ [(c, θ), (a, 1), (b, 1)]) n
      * Gt W (ℋ ++ [(c, θ)]) a b n) / Zh W x z (ℋ ++ [(c, θ), (a, 1), (b, 1)]))

variable {W x z}

/-! ### Bounds for `Q` -/

omit [Fintype X] in
theorem Apart_nonneg (ℋ : List (X × ℝ)) (a b : X) : 0 ≤ Apart W ℋ a b :=
  list_prod_nonneg fun _ => pow_nonneg (one_sub_cl_nonneg _) _

omit [Fintype X] in
theorem Apart_le_one (ℋ : List (X × ℝ)) (a b : X) : Apart W ℋ a b ≤ 1 :=
  list_prod_le_one (fun _ => pow_nonneg (one_sub_cl_nonneg _) _)
    fun _ => pow_le_one₀ (one_sub_cl_nonneg _) (one_sub_cl_le_one _)

theorem Gt_nonneg (ℋ' : List (X × ℝ)) (a b : X) (n : X → ℕ) : 0 ≤ Gt W ℋ' a b n :=
  mul_nonneg (pow_nonneg le_rfl _) (list_prod_nonneg fun _ => pow_nonneg (one_sub_cl_nonneg _) _)

theorem mul_le_one_of {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

theorem Gt_le_one (ℋ' : List (X × ℝ)) (a b : X) (n : X → ℕ) : Gt W ℋ' a b n ≤ 1 :=
  mul_le_one_of (pow_nonneg le_rfl _) (pow_le_one₀ le_rfl zero_le_one)
    (list_prod_le_one (fun _ => pow_nonneg (one_sub_cl_nonneg _) _)
      fun _ => pow_le_one₀ (one_sub_cl_nonneg _) (one_sub_cl_le_one _))

omit [Fintype X] [DecidableEq X] in
theorem list_sum_le {l : List (X × ℝ)} {f g : X × ℝ → ℝ} (h : ∀ e, f e ≤ g e) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (h e) ih

omit [Fintype X] [DecidableEq X] in
theorem sum_list_comm (s : Finset (X → ℕ)) (f : (X → ℕ) → ℝ) (l : List (X × ℝ))
    (g : X × ℝ → (X → ℕ) → ℝ) :
    ∑ n ∈ s, f n * (l.map fun e => g e n).sum = (l.map fun e => ∑ n ∈ s, f n * g e n).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

/-- Bernoulli: `1 - (1 - u)^k ≤ k u` for `u ∈ [0,1]`. -/
theorem one_sub_pow_le (u : ℝ) (hu1 : u ≤ 1) (k : ℕ) : 1 - (1 - u) ^ k ≤ k * u := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) k
  rw [← sub_eq_add_neg] at this
  linarith

theorem one_sub_zero_pow_le (k : ℕ) : 1 - (0 : ℝ) ^ k ≤ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · rw [zero_pow h.ne', sub_zero]; exact_mod_cast h

omit [DecidableEq X] in
theorem one_sub_mul_le {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - a * b ≤ (1 - a) + (1 - b) := by nlinarith

theorem one_sub_Gt_le (ℋ' : List (X × ℝ)) (a b : X) (n : X → ℕ) :
    1 - Gt W ℋ' a b n ≤ (Lc W a b n : ℝ)
      + (ℋ'.map fun e => cl e.2 * ((Lc W e.1 a n : ℝ) + Lc W e.1 b n)).sum := by
  unfold Gt
  refine (one_sub_mul_le (pow_le_one₀ le_rfl zero_le_one)
    (list_prod_le_one (fun _ => pow_nonneg (one_sub_cl_nonneg _) _)
      fun _ => pow_le_one₀ (one_sub_cl_nonneg _) (one_sub_cl_le_one _))).trans ?_
  refine add_le_add (one_sub_zero_pow_le _) ?_
  refine (one_sub_list_prod_le (fun _ => pow_nonneg (one_sub_cl_nonneg _) _)
    fun _ => pow_le_one₀ (one_sub_cl_nonneg _) (one_sub_cl_le_one _)).trans ?_
  refine list_sum_le fun e => ?_
  have := one_sub_pow_le (cl e.2) (cl_le_one _) (Lc W e.1 a n + Lc W e.1 b n)
  push_cast at this
  linarith

theorem Lc_cast (u v : X) (n : X → ℕ) : (Lc W u v n : ℝ) = ∑ y, (n y : ℝ) * Wt W u v y := by
  unfold Lc; push_cast; simp_rw [Wn_cast]

section bounds

variable (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)
include hdiag hx hz

theorem sum_Lc_le (H : List (X × ℝ)) (u v : X) :
    ∑ n ∈ lists 2 W, wt z x n * Φ W H n * (Lc W u v n : ℝ) ≤ z * Kt W x u v * Zh W x z H := by
  simp_rw [Lc_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Kt
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := sum_count_le hdiag hx hz H y
  have hw := Wt_nonneg (W := W) u v y
  calc ∑ n ∈ lists 2 W, wt z x n * Φ W H n * ((n y : ℝ) * Wt W u v y)
      = (∑ n ∈ lists 2 W, wt z x n * Φ W H n * (n y : ℝ)) * Wt W u v y := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => ?_; ring
    _ ≤ (z * x y * Zh W x z H) * Wt W u v y := mul_le_mul_of_nonneg_right h hw
    _ = z * (x y * Wt W u v y) * Zh W x z H := by ring

theorem Qf_nonneg (ℋ : List (X × ℝ)) (c a b : X) (θ : ℝ) : 0 ≤ Qf W x z ℋ c a b θ :=
  mul_nonneg (Apart_nonneg _ _ _) (div_nonneg (Finset.sum_nonneg fun n _ =>
    mul_nonneg (mul_nonneg (wt_nonneg hz hx n) (Φ_nonneg _ _)) (Gt_nonneg _ _ _ _))
    (Zh_pos hdiag hx hz _).le)

theorem Qf_le_one (ℋ : List (X × ℝ)) (c a b : X) (θ : ℝ) : Qf W x z ℋ c a b θ ≤ 1 := by
  unfold Qf
  refine mul_le_one_of (Apart_nonneg _ _ _) (Apart_le_one _ _ _) ?_
  rw [div_le_one (Zh_pos hdiag hx hz _)]
  unfold Zh
  refine Finset.sum_le_sum fun n _ => ?_
  exact mul_le_of_le_one_right (mul_nonneg (wt_nonneg hz hx n) (Φ_nonneg _ _)) (Gt_le_one _ _ _ _)

/-- **Lemma 8.2**, the bound for `1 - Q` (clamped strengths; `cl s = s` for `s ∈ [0,1]`). -/
theorem one_sub_Qf_le (ℋ : List (X × ℝ)) (c a b : X) (θ : ℝ) :
    1 - Qf W x z ℋ c a b θ ≤ (ℋ.map fun e => cl e.2 * Wt W e.1 a b).sum
      + z * (Kt W x a b + ((ℋ ++ [(c, θ)]).map
          fun e => cl e.2 * (Kt W x e.1 a + Kt W x e.1 b)).sum) := by
  set H := ℋ ++ [(c, θ), (a, 1), (b, 1)] with hH
  set Hp := ℋ ++ [(c, θ)] with hHp
  have hZ := Zh_pos hdiag hx hz (W := W) H
  set B := (∑ n ∈ lists 2 W, wt z x n * Φ W H n * Gt W Hp a b n) / Zh W x z H with hB
  have hB1 : B ≤ 1 := by
    rw [hB, div_le_one hZ]; unfold Zh
    exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_right
      (mul_nonneg (wt_nonneg hz hx n) (Φ_nonneg _ _)) (Gt_le_one _ _ _ _)
  have hQ : Qf W x z ℋ c a b θ = Apart W ℋ a b * B := rfl
  rw [hQ]
  refine (one_sub_mul_le (Apart_le_one _ _ _) hB1).trans
    (add_le_add ?_ ?_)
  · unfold Apart
    refine (one_sub_list_prod_le (fun _ => pow_nonneg (one_sub_cl_nonneg _) _)
      fun _ => pow_le_one₀ (one_sub_cl_nonneg _) (one_sub_cl_le_one _)).trans ?_
    refine list_sum_le fun e => ?_
    have := one_sub_pow_le (cl e.2) (cl_le_one _) (Wn W e.1 a b)
    rw [Wn_cast] at this
    linarith
  · -- `1 - B = E''[1 - G]`
    have e1 : 1 - B = (∑ n ∈ lists 2 W, wt z x n * Φ W H n * (1 - Gt W Hp a b n))
        / Zh W x z H := by
      rw [hB]; field_simp
      unfold Zh
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_; ring
    rw [e1, div_le_iff₀ hZ]
    have hw : ∀ n, 0 ≤ wt z x n * Φ W H n := fun n => mul_nonneg (wt_nonneg hz hx n) (Φ_nonneg _ _)
    calc ∑ n ∈ lists 2 W, wt z x n * Φ W H n * (1 - Gt W Hp a b n)
        ≤ ∑ n ∈ lists 2 W, wt z x n * Φ W H n * ((Lc W a b n : ℝ)
            + (Hp.map fun e => cl e.2 * ((Lc W e.1 a n : ℝ) + Lc W e.1 b n)).sum) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (one_sub_Gt_le _ _ _ _) (hw n)
      _ = ∑ n ∈ lists 2 W, wt z x n * Φ W H n * (Lc W a b n : ℝ)
            + (Hp.map fun e => cl e.2 * (∑ n ∈ lists 2 W, wt z x n * Φ W H n * (Lc W e.1 a n : ℝ)
              + ∑ n ∈ lists 2 W, wt z x n * Φ W H n * (Lc W e.1 b n : ℝ))).sum := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [sum_list_comm]
          congr 1
          refine List.map_congr_left fun e _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_; ring
      _ ≤ z * Kt W x a b * Zh W x z H
            + (Hp.map fun e => cl e.2 * (z * Kt W x e.1 a * Zh W x z H
              + z * Kt W x e.1 b * Zh W x z H)).sum := by
          refine add_le_add (sum_Lc_le hdiag hx hz _ _ _) (list_sum_le fun e => ?_)
          exact mul_le_mul_of_nonneg_left (add_le_add (sum_Lc_le hdiag hx hz _ _ _)
            (sum_Lc_le hdiag hx hz _ _ _)) (cl_nonneg _)
      _ = z * (Kt W x a b + (Hp.map fun e => cl e.2 * (Kt W x e.1 a + Kt W x e.1 b)).sum)
            * Zh W x z H := by
          have : ∀ l : List (X × ℝ), (l.map fun e => cl e.2 * (z * Kt W x e.1 a * Zh W x z H
              + z * Kt W x e.1 b * Zh W x z H)).sum
              = z * Zh W x z H * (l.map fun e => cl e.2 * (Kt W x e.1 a + Kt W x e.1 b)).sum := by
            intro l
            induction l with
            | nil => simp
            | cons e l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
          rw [this]; ring

end bounds

end

end Papers.turan_poisson_insertion.S8
