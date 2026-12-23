/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Rate

/-!
# Lemma 5.4: counting two disjoint link edges without multiplicity

With `κ = 46/5`, for every `t > 0`,

`D(t) ≥ (t⁴/8) e^{-7t²/3} M exp(-κ t λ_d / M)`,

where `M = ν'(1)` (`Mmass`) and `λ_d` (`lam`) are as in Section 5.3; the right side is zero if
`M = 0` (in Lean, `M⁻¹ = 0` when `M = 0`, so the right side is then `0`).

The uniform marks of the paper are replaced by the splitting device of `S5Split`: the prefix of
marks at most `u` is the thinned list with means `u z x`. The function
`g(u) = E[F(prefix at u)]`, `F(m) = ∫ 1[Ad r m] dr`, vanishes at `u = 0` and is at most `D(t)`
at `u = 1`; its derivative is the rate of first times, bounded below in `rate_ge`. The
averages `E u* = 4/5`, `E (u*)² = 2/3` of the paper become the moments of the density `4u³`
of the maximal mark, and Jensen's inequality is applied through tangent lines.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The averaged exponent `-7t²/3 - t(Ξ_o + (4/5) Ξ_v)`. -/
@[expose] noncomputable def abarF (W : (X → ℕ) → Prop) (x : X → ℝ) (h t : ℝ) (r a b c e : X) :
    ℝ :=
  -(7 * t ^ 2 / 3) - t * (Xio W x h a b c e + 4 / 5 * Xiv W x h r a b c e)

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h d : ℝ}

theorem exp_tangent (a b : ℝ) : exp b * (1 + a - b) ≤ exp a := by
  have h1 := add_one_le_exp (a - b)
  have h2 : exp a = exp b * exp (a - b) := by rw [← exp_add]; ring_nf
  rw [h2]
  have := (exp_pos b).le
  nlinarith

theorem Fad_zero : Fad W x h d 0 = 0 := by
  unfold Fad
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [indR_of_not, mul_zero]
  rintro ⟨a, b, c, e, hle, -⟩
  have := hle a
  simp only [Pi.add_apply, unit_apply_self, Pi.zero_apply] at this
  omega

theorem Ad_twoDisjoint {r : X} {n : X → ℕ} (hA : Ad W x h d r n) : TwoDisjoint 2 W n r := by
  obtain ⟨a, b, c, e, hle, h1, h2⟩ := hA
  refine ⟨unit a + unit b, unit c + unit e, by rw [← add_assoc]; exact hle, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · exact le_trans (pair_le_four a b c e).1 hle
  · simp [len_add, len_unit]
  · have := Wle_W h1
    rwa [show unit r + unit a + unit b = unit a + unit b + unit r by abel] at this
  · exact le_trans (pair_le_four a b c e).2 hle
  · simp [len_add, len_unit]
  · have := Wle_W h2
    rwa [show unit r + unit c + unit e = unit c + unit e + unit r by abel] at this

theorem Fad_le_disj (hx0 : ∀ i, 0 ≤ x i) (n : X → ℕ) :
    Fad W x h d n ≤ disj (ℓ := 2) (W := W) x n := by
  classical
  unfold Fad disj
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hx0 r)
  by_cases hA : Ad W x h d r n
  · rw [indR_of hA]
    split_ifs with hT
    · exact le_rfl
    · exact absurd (Ad_twoDisjoint hA) hT
  · rw [indR_of_not hA]; split_ifs <;> norm_num

theorem nuI_lin2 (p q : ℝ) (f g : X → X → X → X → X → ℝ) :
    nuI W x h d (fun r a b c e => p * f r a b c e + q * g r a b c e)
      = p * nuI W x h d f + q * nuI W x h d g := by
  rw [nuI_add (fun r a b c e => p * f r a b c e) (fun r a b c e => q * g r a b c e),
    nuI_smul, nuI_smul]

theorem nuI_lin3 (p q s : ℝ) (f g k : X → X → X → X → X → ℝ) :
    nuI W x h d (fun r a b c e => p * f r a b c e + q * g r a b c e + s * k r a b c e)
      = p * nuI W x h d f + q * nuI W x h d g + s * nuI W x h d k := by
  rw [nuI_add (fun r a b c e => p * f r a b c e + q * g r a b c e)
    (fun r a b c e => s * k r a b c e), nuI_lin2, nuI_smul]

section main

variable (hdiag : ∀ i, W (Pi.single i 3)) (hx : ∀ i, 0 < x i) (hreg : Regular 2 W x)
  (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) {t : ℝ} (ht : 0 < t)

include hdiag hx hreg hh hhp ht in
/-- The integrated rate: `D(t) ≥ (t⁴/8) ∫ e^{ā} dν'` with `ā = -7t²/3 - t(Ξ_o + (4/5)Ξ_v)`. -/
theorem D_ge_tangent :
    t ^ 4 / 8 * nuI W x h d (fun r a b c e => wM W x h d r a b c e * exp (abarF W x h t r a b c e))
      ≤ DF 2 W x h t := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set z := t / h
  have hz : 0 < z := div_pos ht hh
  have hp := pmass_pos' hh hhp
  set Z := partition (lists 2 W) x z
  have hZ : 0 < Z := partition_pos _ _ hz.le hx0 (zero_mem_lists hdiag)
  set wE : X → X → X → X → X → ℝ := fun r a b c e =>
    wM W x h d r a b c e * exp (abarF W x h t r a b c e)
  set B0 := nuI W x h d (fun r a b c e => wE r a b c e *
    (1 + (-(2 * t ^ 2) - t * Xio W x h a b c e) - abarF W x h t r a b c e))
  set B1 := nuI W x h d (fun r a b c e => wE r a b c e * (-(t * Xiv W x h r a b c e)))
  set B2 := nuI W x h d (fun r a b c e => wE r a b c e * (-(t ^ 2 / 2)))
  -- the tangent-line polynomial
  have hlin : ∀ u, nuI W x h d (fun r a b c e => wE r a b c e *
      (1 + -((4 + u ^ 2) * t ^ 2 / 2 + t * (Xio W x h a b c e + u * Xiv W x h r a b c e))
        - abarF W x h t r a b c e)) = B0 + u * B1 + u ^ 2 * B2 := by
    intro u
    simp only [B0, B1, B2]
    rw [← nuI_smul, ← nuI_smul, ← nuI_add, ← nuI_add]
    congr 1
    funext r a b c e
    ring
  have hlin1 : B0 + 4 / 5 * B1 + 2 / 3 * B2 = nuI W x h d wE := by
    simp only [B0, B1, B2]
    rw [← nuI_smul, ← nuI_smul, ← nuI_add, ← nuI_add]
    congr 1
    funext r a b c e
    simp only [abarF]
    ring
  -- the derivative inequality
  set Ψ : ℝ → ℝ := fun u => Z * (t ^ 4 / 8) * ((B0 * u ^ 4 + 4 / 5 * B1 * u ^ 5)
    + 2 / 3 * B2 * u ^ 6)
  have hΨ : ∀ u, HasDerivAt Ψ (Z * (t ^ 4 / 8) * ((B0 * (4 * u ^ 3) + 4 / 5 * B1 * (5 * u ^ 4))
      + 2 / 3 * B2 * (6 * u ^ 5))) u := by
    intro u
    have h4 := (hasDerivAt_pow 4 u).const_mul B0
    have h5 := (hasDerivAt_pow 5 u).const_mul (4 / 5 * B1)
    have h6 := (hasDerivAt_pow 6 u).const_mul (2 / 3 * B2)
    refine (((h4.add h5).add h6).const_mul (Z * (t ^ 4 / 8))).congr_deriv ?_
    norm_num
  have hrate : ∀ u, 0 < u → u < 1 →
      Z * (t ^ 4 / 8) * ((B0 * (4 * u ^ 3) + 4 / 5 * B1 * (5 * u ^ 4)) + 2 / 3 * B2 * (6 * u ^ 5))
        ≤ z * ∑ M ∈ S2 W, wt 1 (ubar x z u) M * ∑ k, x k *
          (indR (mergeP M + unit k ∈ lists 2 W) *
            (Fad W x h d (lowP M + unit k) - Fad W x h d (lowP M))) := by
    intro u hu0 hu1
    have h1 := rate_ge (d := d) hdiag hx0 hreg hh hhp ht hu0 hu1
    have h2 : nuI W x h d (fun r a b c e => wE r a b c e *
        (1 + -((4 + u ^ 2) * t ^ 2 / 2 + t * (Xio W x h a b c e + u * Xiv W x h r a b c e))
          - abarF W x h t r a b c e))
        ≤ nuI W x h d (fun r a b c e => wM W x h d r a b c e * Qf W x h t u r a b c e) := by
      refine nuI_mono hx0 hp fun r a b c e h1 h2 => ?_
      simp only [wE, mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_tangent _ _) (wM_nonneg h1 h2)
    rw [hlin] at h2
    have hc : 0 ≤ Z * u ^ 3 * (t ^ 4 / 2) := by positivity
    calc _ = Z * u ^ 3 * (t ^ 4 / 2) * (B0 + u * B1 + u ^ 2 * B2) := by ring
      _ ≤ Z * u ^ 3 * (t ^ 4 / 2) * nuI W x h d (fun r a b c e =>
          wM W x h d r a b c e * Qf W x h t u r a b c e) := mul_le_mul_of_nonneg_left h2 hc
      _ ≤ _ := h1
  -- monotonicity of `g - Ψ`
  set φ : ℝ → ℝ := fun u => numP W x z (Fad W x h d) u - Ψ u
  have hcont : ContinuousOn φ (Set.Icc 0 1) := by
    refine ((continuous_numP (W := W) (x := x) (z := z) (Fad W x h d)).sub ?_).continuousOn
    simp only [Ψ]; fun_prop
  have hderiv : ∀ v ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivWithinAt φ
      (z * ∑ M ∈ S2 W, wt 1 (ubar x z v) M * ∑ k, x k *
          (indR (mergeP M + unit k ∈ lists 2 W) *
            (Fad W x h d (lowP M + unit k) - Fad W x h d (lowP M)))
        - Z * (t ^ 4 / 8) * ((B0 * (4 * v ^ 3) + 4 / 5 * B1 * (5 * v ^ 4))
          + 2 / 3 * B2 * (6 * v ^ 5))) (interior (Set.Icc (0 : ℝ) 1)) v := by
    intro v hv
    rw [interior_Icc] at hv
    exact ((hasDerivAt_numP hdiag hv.1 hv.2 (Fad W x h d)).sub (hΨ v)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv
    (fun v hv => by
      rw [interior_Icc] at hv
      exact sub_nonneg.2 (hrate v hv.1 hv.2))
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [φ, Ψ, numP_zero _ Fad_zero, numP_one] at h01
  -- the endpoint `u = 1`
  have hD : ∑ n ∈ lists 2 W, wt z x n * Fad W x h d n ≤ Z * DF 2 W x h t := by
    have : DF 2 W x h t = (∑ n ∈ lists 2 W, wt z x n * disj (ℓ := 2) (W := W) x n) / Z := rfl
    rw [this, mul_div_cancel₀ _ hZ.ne']
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (Fad_le_disj hx0 n) (wt_nonneg hz.le hx0 n)
  have h1 : Z * (t ^ 4 / 8) * nuI W x h d wE ≤ Z * DF 2 W x h t := by
    rw [← hlin1]; nlinarith
  calc t ^ 4 / 8 * nuI W x h d wE = (Z * (t ^ 4 / 8) * nuI W x h d wE) / Z := by
        field_simp
    _ ≤ (Z * DF 2 W x h t) / Z := div_le_div_of_nonneg_right h1 hZ.le
    _ = DF 2 W x h t := by field_simp

include hdiag hx hreg hh hhp ht in
/-- **Lemma 5.4** (`lem:matching`, (5.5)): with `κ = 46/5`, for every `t > 0`,
`D(t) ≥ (t⁴/8) e^{-7t²/3} M exp(-κ t λ_d / M)`; the right side is `0` when `M = 0`. -/
theorem lemma_5_4 :
    t ^ 4 / 8 * exp (-(7 * t ^ 2 / 3)) * Mmass W x h d *
        exp (-(46 / 5 * t * lam W x h d / Mmass W x h d))
      ≤ DF 2 W x h t := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hp := pmass_pos' hh hhp
  have hD := D_ge_tangent (d := d) hdiag hx hreg hh hhp ht
  set M := Mmass W x h d
  set wE : X → X → X → X → X → ℝ := fun r a b c e =>
    wM W x h d r a b c e * exp (abarF W x h t r a b c e)
  have hM0 : 0 ≤ M := by
    have := nuI_mono (W := W) (x := x) (h := h) (d := d) hx0 hp
      (f := fun _ _ _ _ _ => 0) (g := fun r a b c e => wM W x h d r a b c e)
      fun r a b c e h1 h2 => wM_nonneg h1 h2
    have h0 : nuI W x h d (fun _ _ _ _ _ => 0) = 0 := by simp [nuI]
    rw [h0] at this; exact this
  have ht4 : 0 ≤ t ^ 4 / 8 := by positivity
  rcases hM0.lt_or_eq with hM | hM
  · -- Jensen through the tangent line at the mean exponent
    set A := nuI W x h d (fun r a b c e => wM W x h d r a b c e * abarF W x h t r a b c e) / M
    have hJ : M * exp A ≤ nuI W x h d wE := by
      have h1 : nuI W x h d (fun r a b c e => wM W x h d r a b c e *
          (exp A * (1 + abarF W x h t r a b c e - A))) ≤ nuI W x h d wE :=
        nuI_mono hx0 hp fun r a b c e h1 h2 =>
          mul_le_mul_of_nonneg_left (exp_tangent _ _) (wM_nonneg h1 h2)
      have h2 : nuI W x h d (fun r a b c e => wM W x h d r a b c e *
          (exp A * (1 + abarF W x h t r a b c e - A)))
          = exp A * (1 - A) * M + exp A * nuI W x h d (fun r a b c e =>
            wM W x h d r a b c e * abarF W x h t r a b c e) := by
        have hf : (fun r a b c e => wM W x h d r a b c e *
            (exp A * (1 + abarF W x h t r a b c e - A)))
            = fun r a b c e => exp A * (1 - A) * wM W x h d r a b c e
              + exp A * (wM W x h d r a b c e * abarF W x h t r a b c e) := by
          funext r a b c e; ring
        rw [hf, nuI_lin2]
        rfl
      have h3 : nuI W x h d (fun r a b c e => wM W x h d r a b c e * abarF W x h t r a b c e)
          = A * M := by simp only [A]; field_simp
      rw [h2, h3] at h1
      linarith
    -- the mean exponent
    obtain ⟨hXo, hXv, -⟩ := Xi_le (d := d) hx0 hreg hh hhp
    have hA : nuI W x h d (fun r a b c e => wM W x h d r a b c e * abarF W x h t r a b c e)
        = -(7 * t ^ 2 / 3) * M
          - t * nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xio W x h a b c e)
          - t * (4 / 5) * nuI W x h d (fun r a b c e =>
            wM W x h d r a b c e * Xiv W x h r a b c e) := by
      have hf : (fun r a b c e => wM W x h d r a b c e * abarF W x h t r a b c e)
          = fun r a b c e => -(7 * t ^ 2 / 3) * wM W x h d r a b c e
            + (-t) * (wM W x h d r a b c e * Xio W x h a b c e)
            + (-(t * (4 / 5))) * (wM W x h d r a b c e * Xiv W x h r a b c e) := by
        funext r a b c e; simp only [abarF]; ring
      rw [hf, nuI_lin3]
      simp only [M, Mmass]
      ring
    have hAge : -(7 * t ^ 2 / 3) - 46 / 5 * t * lam W x h d / M ≤ A := by
      simp only [A]
      rw [hA, le_div_iff₀ hM]
      have : t * nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xio W x h a b c e)
          + t * (4 / 5) * nuI W x h d (fun r a b c e =>
            wM W x h d r a b c e * Xiv W x h r a b c e)
          ≤ 46 / 5 * t * lam W x h d := by nlinarith
      have e : (-(7 * t ^ 2 / 3) - 46 / 5 * t * lam W x h d / M) * M
          = -(7 * t ^ 2 / 3) * M - 46 / 5 * t * lam W x h d := by field_simp
      rw [e]; linarith
    calc t ^ 4 / 8 * exp (-(7 * t ^ 2 / 3)) * M * exp (-(46 / 5 * t * lam W x h d / M))
        = t ^ 4 / 8 * (M * exp (-(7 * t ^ 2 / 3) - 46 / 5 * t * lam W x h d / M)) := by
          rw [sub_eq_add_neg, exp_add]; ring
      _ ≤ t ^ 4 / 8 * (M * exp A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.2 hAge) hM.le) ht4
      _ ≤ t ^ 4 / 8 * nuI W x h d wE := mul_le_mul_of_nonneg_left hJ ht4
      _ ≤ _ := hD
  · -- `M = 0`
    rw [← hM, mul_zero, zero_mul]
    have h0 : 0 ≤ nuI W x h d wE := by
      have := nuI_mono (W := W) (x := x) (h := h) (d := d) hx0 hp
        (f := fun _ _ _ _ _ => 0) (g := wE)
        fun r a b c e h1 h2 => mul_nonneg (wM_nonneg h1 h2) (exp_pos _).le
      have h0 : nuI W x h d (fun _ _ _ _ _ => 0) = 0 := by simp [nuI]
      rw [h0] at this; exact this
    exact le_trans (mul_nonneg ht4 h0) hD

end main

end

end Papers.turan_poisson_insertion
