/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Qcoin

/-!
# Propagation over two generations (8.two) and its iteration

Let `χ(c, ℋ) = -log w_ℋ(c)`, `α = z² p / 2`, and let `ζ ≥ 0` solve `ζ = α e^{-2ζ}`. With
`e_m = E_m (χ - ζ)_+` the expectation at depth `m` of the path process, we prove (8.two)

`e_m ≤ ρ e_{m+2} + α (1 - e^{-2ζ}) [m + 1 + (2m + 4) t] Λ`, `ρ = 2α/e`, `t = z h`,

then `e_m ≤ α`, and, for `ρ < 1`, the iterated bound `e_0 ≤ C_t Λ` with

`C_t = α (1 - e^{-2ζ}) ((1 + 4t)/(1 - ρ) + 2ρ(1 + 2t)/(1 - ρ)²)`.

Finally `w ≥ exp(-ζ - e_0)` by Jensen.

The proof of (8.two) is the composition of two pointwise inequalities between functions of a
node, each followed by one average over a fair coin:

* `Ep_le`: `(χ - ζ)_+ ≤ α T[(e^{-2χ} - e^{-2ζ})_+]`,
* `Dp_le`: `(e^{-2χ} - e^{-2ζ})_+ ≤ (1 - e^{-2ζ}) Bnd + (2/e) T[(χ - ζ)_+]`.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset Set MeasureTheory Filter Topology

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ) (z : ℝ)

/-- `χ(c, ℋ) = -log w_ℋ(c)`. -/
@[expose] noncomputable def chi (c : X) (ℋ : List (X × ℝ)) : ℝ := -Real.log (wh W x z ℋ c)

/-- The excess `(χ - ζ)_+`. -/
@[expose] noncomputable def Ep (ζ : ℝ) (c : X) (ℋ : List (X × ℝ)) : ℝ :=
  max (chi W x z c ℋ - ζ) 0

/-- The excess `(e^{-2χ} - e^{-2ζ})_+`. -/
@[expose] noncomputable def Dp (ζ : ℝ) (c : X) (ℋ : List (X × ℝ)) : ℝ :=
  max (Real.exp (-2 * chi W x z c ℋ) - Real.exp (-2 * ζ)) 0

variable {W x z}

/-! ### Real inequalities -/

/-- Convexity of `u ↦ e^{u k}`: `e^{Q k} ≤ 1 - Q + Q e^k` for `Q ∈ [0,1]`. -/
theorem exp_mul_le_convex {Q k : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    Real.exp (Q * k) ≤ 1 - Q + Q * Real.exp k := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ k) (by linarith : 0 ≤ 1 - Q) hQ0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  exact this

/-- `u e^{-u} ≤ 1/e`. -/
theorem mul_exp_neg_le (u : ℝ) : Real.exp (-u) * u ≤ 1 / Real.exp 1 := by
  have h := Real.add_one_le_exp (u - 1)
  have e : Real.exp (u - 1) = Real.exp u / Real.exp 1 := by rw [Real.exp_sub]
  rw [e] at h
  have h1 : u ≤ Real.exp u / Real.exp 1 := by linarith
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-u) * u ≤ Real.exp (-u) * (Real.exp u / Real.exp 1) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 1 / Real.exp 1 := by rw [mul_div_assoc', h2]

/-- The function `y ↦ exp(-2α e^{-y})` equals `e^{-2ζ}` at `2ζ` and has derivative in
`[0, 1/e]`, so `exp(-2α e^{-y}) - e^{-2ζ} ≤ (y - 2ζ)_+ / e`. -/
theorem g_bound {α ζ : ℝ} (hα : 0 ≤ α) (hζ : ζ = α * Real.exp (-2 * ζ)) (y : ℝ) :
    Real.exp (-(2 * α) * Real.exp (-y)) - Real.exp (-2 * ζ)
      ≤ 1 / Real.exp 1 * max (y - 2 * ζ) 0 := by
  set f : ℝ → ℝ := fun y => Real.exp (-(2 * α) * Real.exp (-y)) with hf
  have hd : ∀ y, HasDerivAt f (f y * (2 * α * Real.exp (-y))) y := by
    intro y
    have h1 : HasDerivAt (fun y => -(2 * α) * Real.exp (-y)) (-(2 * α) * (Real.exp (-y) * -1))
        y := ((hasDerivAt_neg y).exp).const_mul _
    convert h1.exp using 1
    simp only [hf]; ring
  have hdiff : Differentiable ℝ f := fun y => (hd y).differentiableAt
  have hder0 : ∀ y, 0 ≤ deriv f y := fun y => by
    rw [(hd y).deriv]
    simp only [hf]
    have := Real.exp_pos (-y)
    positivity
  have hder1 : ∀ y, deriv f y ≤ 1 / Real.exp 1 := fun y => by
    rw [(hd y).deriv]
    simp only [hf]
    have := mul_exp_neg_le (2 * α * Real.exp (-y))
    rw [show -(2 * α) * Real.exp (-y) = -(2 * α * Real.exp (-y)) by ring]
    exact this
  have hf2 : f (2 * ζ) = Real.exp (-2 * ζ) := by
    simp only [hf]
    congr 1
    rw [show -(2 * ζ) = -2 * ζ by ring]
    linear_combination 2 * hζ
  change f y - Real.exp (-2 * ζ) ≤ _
  rw [← hf2]
  rcases le_total y (2 * ζ) with hy | hy
  · have := monotone_of_deriv_nonneg hdiff hder0 hy
    have : 0 ≤ 1 / Real.exp 1 * max (y - 2 * ζ) 0 := by positivity
    linarith
  · have := image_sub_le_mul_sub_of_deriv_le hdiff hder1 hy
    have : y - 2 * ζ ≤ max (y - 2 * ζ) 0 := le_max_left _ _
    have : 0 ≤ 1 / Real.exp 1 := by positivity
    nlinarith

/-- The pointwise inequality behind `Dp_le`. -/
theorem pt_bound {α ζ χ₁ χ₂ Q B : ℝ} (hα : 0 ≤ α) (hζ : ζ = α * Real.exp (-2 * ζ))
    (hζ0 : 0 ≤ ζ) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hB : 1 - Q ≤ B) :
    Real.exp (-(2 * α) * (Real.exp (-χ₁) * Real.exp (-χ₂) * Q))
      ≤ ((1 - Real.exp (-2 * ζ)) * B
        + 2 / Real.exp 1 * ((max (χ₁ - ζ) 0 + max (χ₂ - ζ) 0) / 2)) + Real.exp (-2 * ζ) := by
  set S := χ₁ + χ₂
  have eS : Real.exp (-χ₁) * Real.exp (-χ₂) = Real.exp (-S) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [eS]
  set k := -(2 * α) * Real.exp (-S)
  have e1 : -(2 * α) * (Real.exp (-S) * Q) = Q * k := by ring
  rw [e1]
  have hconv := exp_mul_le_convex (k := k) hQ0 hQ1
  have hg := g_bound hα hζ S
  have hM : max (S - 2 * ζ) 0 ≤ max (χ₁ - ζ) 0 + max (χ₂ - ζ) 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have := le_max_left (χ₁ - ζ) 0; have := le_max_left (χ₂ - ζ) 0
    simp only [S]; linarith
  have hE : 0 ≤ 1 - Real.exp (-2 * ζ) := by
    have : Real.exp (-2 * ζ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hM0 : 0 ≤ max (S - 2 * ζ) 0 := le_max_right _ _
  have he : 0 < 1 / Real.exp 1 := by positivity
  have h1 : (1 - Q) * (1 - Real.exp (-2 * ζ)) ≤ B * (1 - Real.exp (-2 * ζ)) :=
    mul_le_mul_of_nonneg_right hB hE
  have h2 : Q * (Real.exp k - Real.exp (-2 * ζ)) ≤ 1 / Real.exp 1 * max (S - 2 * ζ) 0 := by
    have : Q * (Real.exp k - Real.exp (-2 * ζ)) ≤ Q * (1 / Real.exp 1 * max (S - 2 * ζ) 0) :=
      mul_le_mul_of_nonneg_left hg hQ0
    have : Q * (1 / Real.exp 1 * max (S - 2 * ζ) 0) ≤ 1 / Real.exp 1 * max (S - 2 * ζ) 0 := by
      have := mul_nonneg he.le hM0
      nlinarith
    linarith
  have h3 : 1 / Real.exp 1 * max (S - 2 * ζ) 0
      ≤ 1 / Real.exp 1 * (max (χ₁ - ζ) 0 + max (χ₂ - ζ) 0) :=
    mul_le_mul_of_nonneg_left hM he.le
  have e2 : 2 / Real.exp 1 * ((max (χ₁ - ζ) 0 + max (χ₂ - ζ) 0) / 2)
      = 1 / Real.exp 1 * (max (χ₁ - ζ) 0 + max (χ₂ - ζ) 0) := by ring
  rw [e2]
  nlinarith

/-- `uvQ ≤ (u² + v²)/2` for `Q ∈ [0,1]`, written with the excesses `d₁, d₂`. -/
theorem amgm_bound {χ₁ χ₂ Q d₁ d₂ k : ℝ} (hQ1 : Q ≤ 1)
    (hd1 : Real.exp (-2 * χ₁) - k ≤ d₁) (hd2 : Real.exp (-2 * χ₂) - k ≤ d₂) :
    Real.exp (-χ₁) * Real.exp (-χ₂) * Q ≤ (d₁ + d₂) / 2 + k := by
  have e1 : Real.exp (-2 * χ₁) = Real.exp (-χ₁) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-2 * χ₂) = Real.exp (-χ₂) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [e1] at hd1; rw [e2] at hd2
  have hu := Real.exp_pos (-χ₁); have hv := Real.exp_pos (-χ₂)
  have h1 : Real.exp (-χ₁) * Real.exp (-χ₂) * Q ≤ Real.exp (-χ₁) * Real.exp (-χ₂) := by
    have := mul_pos hu hv
    nlinarith
  nlinarith [sq_nonneg (Real.exp (-χ₁) - Real.exp (-χ₂))]

/-- Iteration of a two-step recursion `e_m ≤ ρ e_{m+2} + β (c₀ + c₁ m)` with `e_m ≤ A`. -/
theorem iter_two {ρ β c₀ c₁ A : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hβ : 0 ≤ β) (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (e : ℕ → ℝ) (hrec : ∀ m : ℕ, e m ≤ ρ * e (m + 2) + β * (c₀ + c₁ * m))
    (hA : ∀ m, e m ≤ A) :
    e 0 ≤ β * (c₀ / (1 - ρ) + 2 * c₁ * ρ / (1 - ρ) ^ 2) := by
  have hN : ∀ N : ℕ, e 0 ≤ β * ∑ k ∈ range N, ρ ^ k * (c₀ + c₁ * (2 * k)) + ρ ^ N * e (2 * N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h := hrec (2 * N)
      have hp : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
      have h' := mul_le_mul_of_nonneg_left h hp
      rw [Finset.sum_range_succ]
      have e2 : 2 * (N + 1) = 2 * N + 2 := by ring
      rw [e2]
      push_cast at h' ⊢
      calc e 0 ≤ β * ∑ k ∈ range N, ρ ^ k * (c₀ + c₁ * (2 * k)) + ρ ^ N * e (2 * N) := ih
        _ ≤ β * ∑ k ∈ range N, ρ ^ k * (c₀ + c₁ * (2 * k))
            + ρ ^ N * (ρ * e (2 * N + 2) + β * (c₀ + c₁ * (2 * N))) := by linarith
        _ = _ := by ring
  have hr : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hs1 : Summable fun n : ℕ => ρ ^ n := summable_geometric_of_lt_one hρ0 hρ1
  have hs2 : Summable fun n : ℕ => (n : ℝ) * ρ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hsum : ∀ N : ℕ, ∑ k ∈ range N, ρ ^ k * (c₀ + c₁ * (2 * k))
      ≤ c₀ / (1 - ρ) + 2 * c₁ * ρ / (1 - ρ) ^ 2 := by
    intro N
    have e : ∑ k ∈ range N, ρ ^ k * (c₀ + c₁ * (2 * k))
        = c₀ * ∑ k ∈ range N, ρ ^ k + 2 * c₁ * ∑ k ∈ range N, (k : ℝ) * ρ ^ k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h1 : ∑ k ∈ range N, ρ ^ k ≤ (1 - ρ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hρ0 hρ1]
      exact hs1.sum_le_tsum _ fun i _ => pow_nonneg hρ0 i
    have h2 : ∑ k ∈ range N, (k : ℝ) * ρ ^ k ≤ ρ / (1 - ρ) ^ 2 := by
      rw [← tsum_coe_mul_geometric_of_norm_lt_one hr]
      exact hs2.sum_le_tsum _ fun i _ => mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hρ0 i)
    rw [e]
    have : c₀ * ∑ k ∈ range N, ρ ^ k ≤ c₀ * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left h1 hc₀
    have : 2 * c₁ * ∑ k ∈ range N, (k : ℝ) * ρ ^ k ≤ 2 * c₁ * (ρ / (1 - ρ) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e3 : c₀ / (1 - ρ) + 2 * c₁ * ρ / (1 - ρ) ^ 2
        = c₀ * (1 - ρ)⁻¹ + 2 * c₁ * (ρ / (1 - ρ) ^ 2) := by ring
    rw [e3]; linarith
  set C := β * (c₀ / (1 - ρ) + 2 * c₁ * ρ / (1 - ρ) ^ 2)
  have hb : ∀ N : ℕ, e 0 ≤ C + ρ ^ N * A := by
    intro N
    have := hN N
    have := mul_le_mul_of_nonneg_left (hsum N) hβ
    have := mul_le_mul_of_nonneg_left (hA (2 * N)) (pow_nonneg hρ0 N)
    linarith
  have hlim : Tendsto (fun N : ℕ => C + ρ ^ N * A) atTop (𝓝 (C + 0 * A)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const A).const_add C
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim hb

/-! ### Continuity in the strengths -/

omit [Fintype X] [DecidableEq X] in
theorem continuous_prod_slot {f : X × ℝ → ℝ} (hf : ∀ v, Continuous fun s => f (v, s))
    (ℋ₀ : List (X × ℝ)) (v : X) (ℋ₁ : List (X × ℝ)) :
    Continuous fun θ => ((ℋ₀ ++ (v, θ) :: ℋ₁).map f).prod := by
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  exact continuous_const.mul ((hf v).mul continuous_const)

theorem continuous_Φ_slot (ℋ₀ : List (X × ℝ)) (v : X) (ℋ₁ : List (X × ℝ)) (n : X → ℕ) :
    Continuous fun θ => Φ W (ℋ₀ ++ (v, θ) :: ℋ₁) n := by
  unfold Φ
  exact continuous_prod_slot (fun u => by dsimp only; exact Continuous.pow (by fun_prop) _) ℋ₀ v ℋ₁

theorem continuous_Zh_slot (ℋ₀ : List (X × ℝ)) (v : X) (ℋ₁ : List (X × ℝ)) :
    Continuous fun θ => Zh W x z (ℋ₀ ++ (v, θ) :: ℋ₁) := by
  unfold Zh
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_Φ_slot ℋ₀ v ℋ₁ n)

section chi

variable (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)

include hdiag hx hz in
theorem continuous_wh_slot (c : X) (ℋ₀ : List (X × ℝ)) (v : X) (ℋ₁ : List (X × ℝ)) :
    Continuous fun θ => wh W x z (ℋ₀ ++ (v, θ) :: ℋ₁) c := by
  unfold wh
  have e : ∀ θ : ℝ, ℋ₀ ++ (v, θ) :: ℋ₁ ++ [(c, 1)] = ℋ₀ ++ (v, θ) :: (ℋ₁ ++ [(c, 1)]) :=
    fun θ => by simp
  simp only [e]
  exact (continuous_Zh_slot _ _ _).div (continuous_Zh_slot _ _ _)
    fun θ => (Zh_pos hdiag hx hz _).ne'

include hdiag hx hz in
theorem exp_neg_chi (c : X) (ℋ : List (X × ℝ)) : Real.exp (-chi W x z c ℋ) = wh W x z ℋ c := by
  unfold chi; rw [neg_neg, Real.exp_log (wh_pos hdiag hx hz ℋ c)]

include hdiag hx hz in
theorem chi_nonneg (c : X) (ℋ : List (X × ℝ)) : 0 ≤ chi W x z c ℋ := by
  unfold chi
  exact neg_nonneg.2 (Real.log_nonpos (wh_pos hdiag hx hz ℋ c).le (wh_le_one hdiag hx hz ℋ c))

include hdiag hx hz in
theorem chi_le_log (c : X) (ℋ : List (X × ℝ)) : chi W x z c ℋ ≤ Real.log (Zh W x z []) := by
  unfold chi
  have h0 := Zh_pos (W := W) hdiag hx hz []
  have := Real.log_le_log (by positivity) (wh_ge hdiag hx hz ℋ c)
  rw [one_div, Real.log_inv] at this
  linarith

include hdiag hx hz in
theorem chi_nice : Nice (chi W x z) where
  cont c ℋ₀ v ℋ₁ := by
    unfold chi
    exact ((continuous_wh_slot hdiag hx hz c ℋ₀ v ℋ₁).log
      fun θ => (wh_pos hdiag hx hz _ c).ne').neg
  bdd _ := ⟨Real.log (Zh W x z []), fun c ℋ _ => abs_le.2
    ⟨by linarith [chi_nonneg hdiag hx hz c ℋ,
      Real.log_nonneg (one_le_Zh (W := W) (x := x) (z := z) hdiag hx hz [])],
      chi_le_log hdiag hx hz c ℋ⟩⟩

include hdiag hx hz in
theorem Ep_nice (ζ : ℝ) : Nice (Ep W x z ζ) :=
  (chi_nice hdiag hx hz).comp (φ := fun y => max (y - ζ) 0) (by fun_prop)

include hdiag hx hz in
theorem Dp_nice (ζ : ℝ) : Nice (Dp W x z ζ) :=
  (chi_nice hdiag hx hz).comp (φ := fun y => max (Real.exp (-2 * y) - Real.exp (-2 * ζ)) 0)
    (by fun_prop)

include hdiag hx hz in
theorem Qf_cont (ℋ : List (X × ℝ)) (c : X) : Cθ fun a b θ => Qf W x z ℋ c a b θ := by
  intro a b
  unfold Qf
  refine continuous_const.mul (Continuous.div ?_ (continuous_Zh_slot ℋ c _)
    fun θ => (Zh_pos hdiag hx hz _).ne')
  refine continuous_finsetSum _ fun n _ =>
    (continuous_const.mul (continuous_Φ_slot ℋ c _ n)).mul ?_
  unfold Gt
  exact continuous_const.mul
    (continuous_prod_slot (fun u => by dsimp only; exact Continuous.pow (by fun_prop) _) ℋ c [])

include hdiag hx hz in
/-- Lemma 8.2 in terms of `χ` and `Avg`. -/
theorem chi_eq (hp : pmass 2 W x ≠ 0) (c : X) (ℋ : List (X × ℝ)) :
    chi W x z c ℋ = z ^ 2 * pmass 2 W x / 2 * Avg W x (fun a b θ =>
      Real.exp (-chi W x z a (ℋ ++ [(c, θ)])) * Real.exp (-chi W x z b (ℋ ++ [(c, θ), (a, 1)]))
        * Qf W x z ℋ c a b θ) c := by
  simp only [exp_neg_chi hdiag hx hz]
  exact lemma_8_2 hdiag hx hz hp ℋ c

include hdiag hx hz in
theorem integrand_cθ (c : X) (ℋ : List (X × ℝ)) :
    Cθ fun a b θ => Real.exp (-chi W x z a (ℋ ++ [(c, θ)]))
      * Real.exp (-chi W x z b (ℋ ++ [(c, θ), (a, 1)])) * Qf W x z ℋ c a b θ := fun a b =>
  ((((chi_nice hdiag hx hz).cont a ℋ c []).neg.rexp).mul
    (((chi_nice hdiag hx hz).cont b ℋ c [(a, 1)]).neg.rexp)).mul (Qf_cont hdiag hx hz ℋ c a b)

end chi

/-! ### The two pointwise inequalities -/

section two

variable (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)
  (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x)

include hdiag hx hz hp hreg in
/-- `(χ - ζ)_+ ≤ α T[(e^{-2χ} - e^{-2ζ})_+]`. -/
theorem Ep_le {ζ : ℝ} (hζ : ζ = z ^ 2 * pmass 2 W x / 2 * Real.exp (-2 * ζ)) (c : X)
    (ℋ : List (X × ℝ)) :
    Ep W x z ζ c ℋ ≤ z ^ 2 * pmass 2 W x / 2 * Tstep W x (Dp W x z ζ) c ℋ := by
  set α := z ^ 2 * pmass 2 W x / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  have hD := Dp_nice hdiag hx hz (W := W) ζ
  have hT0 : 0 ≤ Tstep W x (Dp W x z ζ) c ℋ := by
    have := Tstep_mono hx hp (Nice.const 0) hD (fun c ℋ => le_max_right _ _) c ℋ
    rwa [Tstep_const hp hreg] at this
  have key : chi W x z c ℋ ≤ α * (Tstep W x (Dp W x z ζ) c ℋ + Real.exp (-2 * ζ)) := by
    rw [chi_eq hdiag hx hz hp.ne' c ℋ]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    have hT : Tstep W x (Dp W x z ζ) c ℋ + Real.exp (-2 * ζ)
        = Avg W x (fun a b θ => (Dp W x z ζ a (ℋ ++ [(c, θ)])
          + Dp W x z ζ b (ℋ ++ [(c, θ), (a, 1)])) / 2 + Real.exp (-2 * ζ)) c := by
      rw [Avg_add (hD.cθ c ℋ) (fun _ _ => continuous_const) c, Avg_const hp hreg]; rfl
    rw [hT]
    refine Avg_mono hx hp (integrand_cθ hdiag hx hz c ℋ)
      ((hD.cθ c ℋ).add fun _ _ => continuous_const) c fun a b θ _ => ?_
    exact amgm_bound (Qf_le_one hdiag hx hz ℋ c a b θ)
      (le_max_left _ _) (le_max_left _ _)
  refine max_le ?_ (mul_nonneg hα0 hT0)
  rw [hα] at key hζ ⊢
  linarith

include hdiag hx hz hp hreg in
theorem Bnd_nonneg (c : X) (ℋ : List (X × ℝ)) : 0 ≤ Bnd W x z c ℋ := by
  have := Avg_mono hx hp (fun _ _ => continuous_const) (bnd_cont (W := W) (x := x) (z := z) ℋ c)
    c fun a b θ _ => by
      have h1 := one_sub_Qf_le hdiag hx hz ℋ c a b θ
      have h2 := Qf_le_one hdiag hx hz ℋ c a b θ
      change (0 : ℝ) ≤ bnd W x z ℋ c a b θ
      unfold bnd; linarith
  rwa [Avg_const hp hreg] at this

include hdiag hx hz hp hreg in
/-- `(e^{-2χ} - e^{-2ζ})_+ ≤ (1 - e^{-2ζ}) Bnd + (2/e) T[(χ - ζ)_+]`. -/
theorem Dp_le {ζ : ℝ} (hζ : ζ = z ^ 2 * pmass 2 W x / 2 * Real.exp (-2 * ζ)) (hζ0 : 0 ≤ ζ)
    (c : X) (ℋ : List (X × ℝ)) :
    Dp W x z ζ c ℋ ≤ (1 - Real.exp (-2 * ζ)) * Bnd W x z c ℋ
      + 2 / Real.exp 1 * Tstep W x (Ep W x z ζ) c ℋ := by
  set α := z ^ 2 * pmass 2 W x / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  have hE := Ep_nice hdiag hx hz (W := W) ζ
  set G : X → X → ℝ → ℝ := fun a b θ => Real.exp (-chi W x z a (ℋ ++ [(c, θ)]))
      * Real.exp (-chi W x z b (ℋ ++ [(c, θ), (a, 1)])) * Qf W x z ℋ c a b θ with hG
  have hGc : Cθ G := integrand_cθ hdiag hx hz c ℋ
  have hkG : Cθ fun a b θ => -(2 * α) * G a b θ := fun a b => continuous_const.mul (hGc a b)
  have h1 : -2 * chi W x z c ℋ = Avg W x (fun a b θ => -(2 * α) * G a b θ) c := by
    rw [Avg_const_mul, chi_eq hdiag hx hz hp.ne' c ℋ]; ring
  have h2 : Real.exp (-2 * chi W x z c ℋ)
      ≤ Avg W x (fun a b θ => Real.exp (-(2 * α) * G a b θ)) c := by
    rw [h1]; exact exp_Avg_le hx hp hreg hkG c
  set k := Real.exp (-2 * ζ)
  set g₁ : X → X → ℝ → ℝ := fun a b θ => (1 - k) * bnd W x z ℋ c a b θ
  set g₂ : X → X → ℝ → ℝ := fun a b θ => 2 / Real.exp 1 * ((Ep W x z ζ a (ℋ ++ [(c, θ)])
      + Ep W x z ζ b (ℋ ++ [(c, θ), (a, 1)])) / 2)
  have hg₁ : Cθ g₁ := fun a b => continuous_const.mul (bnd_cont ℋ c a b)
  have hg₂ : Cθ g₂ := fun a b => continuous_const.mul (hE.cθ c ℋ a b)
  have h3 : Avg W x (fun a b θ => Real.exp (-(2 * α) * G a b θ)) c
      ≤ Avg W x (fun a b θ => (g₁ a b θ + g₂ a b θ) + k) c := by
    refine Avg_mono hx hp (fun a b => (hkG a b).rexp)
      ((hg₁.add hg₂).add fun _ _ => continuous_const) c fun a b θ _ => ?_
    exact pt_bound hα0 hζ hζ0 (Qf_nonneg hdiag hx hz ℋ c a b θ)
      (Qf_le_one hdiag hx hz ℋ c a b θ) (one_sub_Qf_le hdiag hx hz ℋ c a b θ)
  have h4 : Avg W x (fun a b θ => (g₁ a b θ + g₂ a b θ) + k) c
      = (1 - k) * Bnd W x z c ℋ + 2 / Real.exp 1 * Tstep W x (Ep W x z ζ) c ℋ + k := by
    rw [Avg_add (g₁ := fun a b θ => g₁ a b θ + g₂ a b θ) (g₂ := fun _ _ _ => k) (hg₁.add hg₂)
      (fun _ _ => continuous_const) c, Avg_const hp hreg, Avg_add hg₁ hg₂ c]
    simp only [g₁, g₂]
    rw [Avg_const_mul (g := bnd W x z ℋ c), Avg_const_mul (g := fun a b θ =>
      (Ep W x z ζ a (ℋ ++ [(c, θ)]) + Ep W x z ζ b (ℋ ++ [(c, θ), (a, 1)])) / 2)]
    rfl
  have hB := Bnd_nonneg hdiag hx hz hp hreg c ℋ
  have hT0 : 0 ≤ Tstep W x (Ep W x z ζ) c ℋ := by
    have := Tstep_mono hx hp (Nice.const 0) hE (fun c ℋ => le_max_right _ _) c ℋ
    rwa [Tstep_const hp hreg] at this
  have hk : k ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine max_le ?_ (by positivity)
  linarith

end two

/-! ### The recursion (8.two) and its iteration -/

section rec

variable {h : ℝ} (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)
  (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)

include hdiag hx hz hp hreg hh hhp in
/-- **(8.two)**: `e_m ≤ ρ e_{m+2} + α (1 - e^{-2ζ}) [m + 1 + (2m + 4) t] Λ`. -/
theorem eq_two {ζ : ℝ} (hζ : ζ = z ^ 2 * pmass 2 W x / 2 * Real.exp (-2 * ζ)) (hζ0 : 0 ≤ ζ)
    (m : ℕ) :
    Ex W x m (Ep W x z ζ) ≤ 2 * (z ^ 2 * pmass 2 W x / 2) / Real.exp 1
        * Ex W x (m + 2) (Ep W x z ζ)
      + z ^ 2 * pmass 2 W x / 2 * (1 - Real.exp (-2 * ζ))
        * ((m + 1) + (2 * m + 4) * (z * h)) * Lam W x h := by
  set α := z ^ 2 * pmass 2 W x / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  have hE := Ep_nice hdiag hx hz (W := W) ζ
  have hD := Dp_nice hdiag hx hz (W := W) ζ
  have hk : Real.exp (-2 * ζ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : Ex W x m (Ep W x z ζ) ≤ α * Ex W x (m + 1) (Dp W x z ζ) := by
    rw [Ex_succ, ← Ex_const_mul]
    exact Ex_mono hx hp hreg hE ((hD.tstep hx hp hreg).const_mul α)
      (fun c ℋ => Ep_le hdiag hx hz hp hreg hζ c ℋ) m
  have h2 : Ex W x (m + 1) (Dp W x z ζ) ≤ (1 - Real.exp (-2 * ζ)) * Ex W x (m + 1) (Bnd W x z)
      + 2 / Real.exp 1 * Ex W x (m + 2) (Ep W x z ζ) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Ex_succ (m + 1), ← Ex_const_mul, ← Ex_const_mul,
      ← Ex_add hx hp hreg (Bnd_nice.const_mul _) ((hE.tstep hx hp hreg).const_mul _)]
    exact Ex_mono hx hp hreg hD ((Bnd_nice.const_mul _).add
      ((hE.tstep hx hp hreg).const_mul _)) (fun c ℋ => Dp_le hdiag hx hz hp hreg hζ hζ0 c ℋ) _
  have h3 := Ex_Bnd_le hx hp hreg hh hhp hz (m + 1)
  push_cast at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - Real.exp (-2 * ζ))
  have h2' : Ex W x (m + 1) (Dp W x z ζ) ≤ (1 - Real.exp (-2 * ζ)) * (((m : ℝ) + 1
      + (2 * ((m : ℝ) + 1) + 2) * (z * h)) * Lam W x h)
      + 2 / Real.exp 1 * Ex W x (m + 2) (Ep W x z ζ) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h2' hα0
  calc Ex W x m (Ep W x z ζ) ≤ α * Ex W x (m + 1) (Dp W x z ζ) := h1
    _ ≤ α * ((1 - Real.exp (-2 * ζ)) * (((m : ℝ) + 1 + (2 * ((m : ℝ) + 1) + 2) * (z * h))
          * Lam W x h) + 2 / Real.exp 1 * Ex W x (m + 2) (Ep W x z ζ)) := h5
    _ = _ := by ring

include hdiag hx hz hp hreg in
/-- `e_m ≤ α`. -/
theorem Ex_Ep_le (hsum : ∑ i, x i = 1) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (m : ℕ) :
    Ex W x m (Ep W x z ζ) ≤ z ^ 2 * pmass 2 W x / 2 := by
  set α := z ^ 2 * pmass 2 W x / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  have hpt : ∀ c ℋ, Ep W x z ζ c ℋ ≤ α := by
    intro c ℋ
    have key : chi W x z c ℋ ≤ α := by
      rw [chi_eq hdiag hx hz hp.ne' c ℋ]
      have : Avg W x (fun a b θ => Real.exp (-chi W x z a (ℋ ++ [(c, θ)]))
          * Real.exp (-chi W x z b (ℋ ++ [(c, θ), (a, 1)])) * Qf W x z ℋ c a b θ) c ≤ 1 := by
        have := Avg_mono hx hp (integrand_cθ hdiag hx hz c ℋ) (fun _ _ => continuous_const) c
          fun a b θ _ => (show _ ≤ (1 : ℝ) by
            have e1 := Real.exp_le_one_iff.2
              (neg_nonpos.2 (chi_nonneg hdiag hx hz a (ℋ ++ [(c, θ)])))
            have e2 := Real.exp_le_one_iff.2
              (neg_nonpos.2 (chi_nonneg hdiag hx hz b (ℋ ++ [(c, θ), (a, 1)])))
            have q0 := Qf_nonneg hdiag hx hz ℋ c a b θ
            have q1 := Qf_le_one hdiag hx hz ℋ c a b θ
            have p1 := Real.exp_pos (-chi W x z a (ℋ ++ [(c, θ)]))
            have p2 := Real.exp_pos (-chi W x z b (ℋ ++ [(c, θ), (a, 1)]))
            calc _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
              _ = 1 := by ring)
        rwa [Avg_const hp hreg] at this
      calc α * _ ≤ α * 1 := mul_le_mul_of_nonneg_left this hα0
        _ = α := mul_one α
    exact max_le (by linarith) hα0
  have := Ex_mono hx hp hreg (Ep_nice hdiag hx hz ζ) (Nice.const α) hpt m
  rwa [Ex_const hp hreg hsum] at this

include hdiag hx hz hp hreg hh hhp in
/-- The iterated bound `e_s ≤ C Λ` from depth `s`, with `t = z h`, `ρ = 2α/e < 1`. -/
theorem Ex_Ep_iter (hsum : ∑ i, x i = 1) {ζ : ℝ}
    (hζ : ζ = z ^ 2 * pmass 2 W x / 2 * Real.exp (-2 * ζ)) (hζ0 : 0 ≤ ζ)
    (hρ : 2 * (z ^ 2 * pmass 2 W x / 2) / Real.exp 1 < 1) (s : ℕ) :
    Ex W x s (Ep W x z ζ) ≤ z ^ 2 * pmass 2 W x / 2 * (1 - Real.exp (-2 * ζ))
      * (((s + 1) + (2 * s + 4) * (z * h)) / (1 - 2 * (z ^ 2 * pmass 2 W x / 2) / Real.exp 1)
        + 2 * (1 + 2 * (z * h)) * (2 * (z ^ 2 * pmass 2 W x / 2) / Real.exp 1)
          / (1 - 2 * (z ^ 2 * pmass 2 W x / 2) / Real.exp 1) ^ 2) * Lam W x h := by
  set α := z ^ 2 * pmass 2 W x / 2 with hα
  set ρ := 2 * α / Real.exp 1 with hρdef
  have hα0 : 0 ≤ α := by positivity
  have hΛ : 0 ≤ Lam W x h := by
    have := sumK2 (W := W) (x := x) hp hh
    have h0 : 0 ≤ ∑ a, ∑ b, x a * x b * Kt W x a b ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hx a) (hx b)) (sq_nonneg _)
    have : 0 < pmass 2 W x * h := mul_pos hp hh
    nlinarith
  have hk : Real.exp (-2 * ζ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ht : 0 ≤ z * h := mul_nonneg hz hh.le
  have hβ : 0 ≤ α * (1 - Real.exp (-2 * ζ)) * Lam W x h :=
    mul_nonneg (mul_nonneg hα0 (by linarith)) hΛ
  have := iter_two (ρ := ρ) (β := α * (1 - Real.exp (-2 * ζ)) * Lam W x h)
    (c₀ := (s + 1) + (2 * s + 4) * (z * h)) (c₁ := 1 + 2 * (z * h)) (A := α) (by positivity) hρ hβ
    (by positivity) (by positivity) (fun m => Ex W x (s + m) (Ep W x z ζ)) (fun m => by
      have h := eq_two hdiag hx hz hp hreg hh hhp hζ hζ0 (s + m)
      rw [show s + m + 2 = s + (m + 2) by ring] at h
      push_cast at h
      calc _ ≤ _ := h
        _ = _ := by ring)
    (fun m => Ex_Ep_le hdiag hx hz hp hreg hsum hζ0 _)
  simp only [add_zero] at this
  calc _ ≤ _ := this
    _ = _ := by ring

include hdiag hx hz in
/-- Jensen at the root: `w ≥ exp(-ζ - e_0)`. -/
theorem w_ge_exp (hsum : ∑ i, x i = 1) (ζ : ℝ) :
    Real.exp (-ζ - Ex W x 0 (Ep W x z ζ)) ≤ expect (lists 2 W) x z (ins (lists 2 W) x) := by
  rw [← sum_wh_nil hdiag, Ex_zero]
  set m := ∑ c, x c * chi W x z c [] with hm
  have h1 : m ≤ ζ + ∑ c, x c * Ep W x z ζ c [] := by
    have : ∀ c, x c * chi W x z c [] ≤ x c * ζ + x c * Ep W x z ζ c [] := fun c => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hx c)
      have := le_max_left (chi W x z c [] - ζ) 0
      unfold Ep; linarith
    calc m ≤ ∑ c, (x c * ζ + x c * Ep W x z ζ c []) := Finset.sum_le_sum fun c _ => this c
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  have h2 : Real.exp (-m) ≤ ∑ c, x c * wh W x z [] c := by
    have : ∀ c, x c * (Real.exp (-m) * (1 - (chi W x z c [] - m))) ≤ x c * wh W x z [] c :=
      fun c => by
        refine mul_le_mul_of_nonneg_left ?_ (hx c)
        rw [← exp_neg_chi hdiag hx hz]
        have := Real.add_one_le_exp (-(chi W x z c [] - m))
        have e : Real.exp (-chi W x z c []) = Real.exp (-m) * Real.exp (-(chi W x z c [] - m)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e]
        have := Real.exp_pos (-m)
        nlinarith
    calc Real.exp (-m) = ∑ c, x c * (Real.exp (-m) * (1 - (chi W x z c [] - m))) := by
          rw [show ∑ c, x c * (Real.exp (-m) * (1 - (chi W x z c [] - m)))
              = ∑ c, (Real.exp (-m) * (1 + m) * x c - Real.exp (-m) * (x c * chi W x z c []))
              from Finset.sum_congr rfl fun c _ => by ring, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hm]
          ring
      _ ≤ _ := Finset.sum_le_sum fun c _ => this c
  calc Real.exp (-ζ - ∑ c, x c * Ep W x z ζ c []) ≤ Real.exp (-m) :=
        Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := h2

end rec

end

end Papers.turan_poisson_insertion.S8
