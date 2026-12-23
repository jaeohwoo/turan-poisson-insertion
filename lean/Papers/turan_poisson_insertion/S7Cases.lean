/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7CertSound
public import Papers.turan_poisson_insertion.S7Codeg

/-!
# §7.2: the case analysis, and soundness of the checker

`scoreR k₁ k₂ k₃` is the one-dimensional score (7.2) with the certified rational bounds
`IloL i ≤ I_i` and `JhiL i ≥ J_i`. If the kernel facts `CertFacts` hold (they are proved in
`S7Kernel*.lean`), then `scoreR k > ε₃ = 0.04248` for every `k ∈ [0, ∞)³` (`score_gt`).

The proof follows §7.2: on an interval `σ ∈ [σ⁻, σ⁺]` replace `B(σ)` by `B(σ⁻)` and `Γ_j(σ)`
by the certified lower bounds at `σ⁺`;

* if `d_{i-1} < m ≤ d_i` the score is at least a quadratic in `σ` (using `∑ k_i² ≥ σ²/3` or
  `∑ k_i² ≤ n d² + (σ - n d)²`), whose minimum on the interval is at least the smallest
  Bernstein coefficient (`bern_quad`);
* if `m > τ` the score is at least a concave function of `Y ∈ [τ, y⁺]` (`conc_min`);
* if `σ ≥ 45` the score is at least `𝒞₀ + (B(45) - 3τ D₀(3τ))/3`.
-/

namespace Papers.turan_poisson_insertion.S7

open Finset Set

public section

/-- The facts checked by the kernel in `S7KernelA.lean`. -/
structure CertFacts : Prop where
  hF : FComp = FL
  hcs0 : leList csL0 (csExact 0) = true
  hcs1 : leList csL1 (csExact 1) = true
  hD0 : D0Comp = D0L
  hD1 : D1Comp = D1L
  hDa : DaComp = DaL
  hV0 : V0Comp = V0L
  hP0 : P0Comp = P0L
  hcheck : checkAll = true

/-- One term of the sum in (7.2), over `ℝ`. -/
@[expose] noncomputable def rowTR (i : ℕ) (z : ℝ) : ℝ := (rowA i : ℝ) - (rowB i : ℝ) * z / 3

/-- **The score (7.2)**, with the certified rational bounds `IloL`, `JhiL` for `I_i`, `J_i`. -/
@[expose] noncomputable def scoreR (k₁ k₂ k₃ : ℝ) : ℝ :=
  (baseQ : ℝ) + Phi k₁ k₂ k₃ / 3
    + ∑ i ∈ range 4, (if mx3 k₁ k₂ k₃ ≤ (dQ i : ℝ) then rowTR i (sig3 k₁ k₂ k₃) else 0)

/-! ### Real versions of the checker's bounds -/

/-- Real version of `tailQ`. -/
@[expose] noncomputable def tailR (i : ℕ) (z : ℝ) : ℝ :=
  (if i ≤ 0 then rowTR 0 z else 0) + (if i ≤ 1 then rowTR 1 z else 0)
    + (if i ≤ 2 then rowTR 2 z else 0) + (if i ≤ 3 then rowTR 3 z else 0)

/-- Real version of `uQ`. -/
@[expose] noncomputable def uR (n : ℕ) (d g1 : ℚ) (z : ℝ) : ℝ :=
  if g1 ≤ RfL then z ^ 2 / 3 else (n : ℝ) * (d : ℝ) ^ 2 + (z - (n : ℝ) * (d : ℝ)) ^ 2

/-- Real version of `lowPQ`. -/
@[expose] noncomputable def lowPR (i n : ℕ) (g0 g1 B : ℚ) (z : ℝ) : ℝ :=
  (baseQ : ℝ) + tailR i z + ((B : ℝ) + z * ((g0 : ℝ) - (D0L : ℝ) - (D1L : ℝ) * z)
    + (g1 : ℝ) * (z ^ 2 - uR n (dQ i) g1 z) + (V0L : ℝ) * z ^ 2 / 3
    + (RfL : ℝ) * (uR n (dQ i) g1 z - z ^ 2 / 3)) / 3

/-- Real version of `highQq`. -/
@[expose] noncomputable def highQR (l g0 g1 B : ℚ) (Y : ℝ) : ℝ :=
  (baseQ : ℝ) + ((B : ℝ) + Y * ((g0 : ℝ) - (D0L : ℝ) - (D1L : ℝ) * Y)
    + (g1 : ℝ) * (l : ℝ) * (Y - (tauQ : ℝ)) + (V0L : ℝ) * Y ^ 2 / 3
    + (RfL : ℝ) * (3 * (tauQ : ℝ) - Y) ^ 2 / 6) / 3

/-- Real version of `highRq`. -/
@[expose] noncomputable def highRR (l : ℚ) (Y : ℝ) : ℝ :=
  ((DaL : ℝ) - (tauQ : ℝ) * (V0L : ℝ)) / 3
    * ((tauQ : ℝ) * ((l : ℝ) - Y) / ((tauQ : ℝ) + (l : ℝ) - Y))

theorem tailQ_cast (i : ℕ) (q : ℚ) : ((tailQ i q : ℚ) : ℝ) = tailR i (q : ℝ) := by
  unfold tailQ tailR rowT rowTR
  split_ifs <;> push_cast <;> ring

theorem lowPQ_cast (i n : ℕ) (g0 g1 B q : ℚ) :
    ((lowPQ i n g0 g1 B q : ℚ) : ℝ) = lowPR i n g0 g1 B (q : ℝ) := by
  unfold lowPQ lowPR
  rw [Rat.cast_add, Rat.cast_add, tailQ_cast]
  unfold uQ uR
  split_ifs <;> push_cast <;> ring

theorem highQq_cast (l g0 g1 B q : ℚ) :
    ((highQq l g0 g1 B q : ℚ) : ℝ) = highQR l g0 g1 B (q : ℝ) := by
  unfold highQq highQR; push_cast; ring

theorem highRq_cast (l q : ℚ) : ((highRq l q : ℚ) : ℝ) = highRR l (q : ℝ) := by
  unfold highRq highRR; push_cast; ring

/-! ### Bisection, Bernstein coefficients, concavity -/

theorem bisect_sound {ok : ℚ → ℚ → Bool} {P : ℝ → Prop}
    (hok : ∀ l h : ℚ, ok l h = true → ∀ z : ℝ, (l : ℝ) ≤ z → z ≤ (h : ℝ) → P z) :
    ∀ (n : ℕ) (l h : ℚ), bisect ok n l h = true →
      ∀ z : ℝ, (l : ℝ) ≤ z → z ≤ (h : ℝ) → P z := by
  intro n
  induction n with
  | zero => intro l h hb; exact hok l h hb
  | succ n ih =>
    intro l h hb z hl hz
    simp only [bisect, Bool.or_eq_true, Bool.and_eq_true] at hb
    rcases hb with hb | ⟨h1, h2⟩
    · exact hok l h hb z hl hz
    · rcases le_total z (((l + h) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih l _ h1 z hl hm
      · exact ih _ h h2 z hm hz

/-- The minimum of a quadratic on `[l, h]` is at least its smallest Bernstein coefficient. -/
theorem bern_quad {f : ℝ → ℝ}
    (hf : ∀ w, f w = f 0 + (f 1 - f (-1)) / 2 * w + ((f 1 + f (-1)) / 2 - f 0) * w ^ 2)
    {l h z : ℝ} (hl : l ≤ z) (hz : z ≤ h) :
    min (min (f l) (f h)) (2 * f ((l + h) / 2) - (f l + f h) / 2) ≤ f z := by
  set μ := min (min (f l) (f h)) (2 * f ((l + h) / 2) - (f l + f h) / 2) with hμ
  have m1 : μ ≤ f l := le_trans (min_le_left _ _) (min_le_left _ _)
  have m2 : μ ≤ f h := le_trans (min_le_left _ _) (min_le_right _ _)
  have m3 : μ ≤ 2 * f ((l + h) / 2) - (f l + f h) / 2 := min_le_right _ _
  rcases (hl.trans hz).eq_or_lt with heq | hlt
  · have : z = l := le_antisymm (heq ▸ hz) hl
    rw [this]; exact m1
  · set u := (z - l) / (h - l) with hu
    have hd : 0 < h - l := sub_pos.2 hlt
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hd.le
    have hu1 : u ≤ 1 := by rw [hu, div_le_one hd]; linarith
    have hzu : z = l + u * (h - l) := by rw [hu]; field_simp; ring
    set A := f 0
    set B := (f 1 - f (-1)) / 2
    set C := (f 1 + f (-1)) / 2 - f 0
    have key : f z = (1 - u) ^ 2 * f l + 2 * u * (1 - u) * (2 * f ((l + h) / 2) - (f l + f h) / 2)
        + u ^ 2 * f h := by
      rw [hf z, hf l, hf h, hf ((l + h) / 2), hzu]; ring
    rw [key]
    have a1 : (1 - u) ^ 2 * μ ≤ (1 - u) ^ 2 * f l := mul_le_mul_of_nonneg_left m1 (sq_nonneg _)
    have a2 : 2 * u * (1 - u) * μ ≤ 2 * u * (1 - u) * (2 * f ((l + h) / 2) - (f l + f h) / 2) :=
      mul_le_mul_of_nonneg_left m3 (by nlinarith)
    have a3 : u ^ 2 * μ ≤ u ^ 2 * f h := mul_le_mul_of_nonneg_left m2 (sq_nonneg _)
    nlinarith

theorem inv_convex {wa wb θ : ℝ} (ha : 0 < wa) (hb : 0 < wb) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1 / ((1 - θ) * wa + θ * wb) ≤ (1 - θ) / wa + θ / wb := by
  have hw : 0 < (1 - θ) * wa + θ * wb := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using ha
    · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 h1) ha.le]
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ hw (mul_pos ha hb)]
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (wa - wb))]

/-- A concave quadratic plus `K τ (l - Y)/(τ + l - Y)` with `K ≥ 0` attains its minimum over
`[a, b]` at an endpoint. -/
theorem conc_min {q : ℝ → ℝ}
    (hq : ∀ w, q w = q 0 + (q 1 - q (-1)) / 2 * w + ((q 1 + q (-1)) / 2 - q 0) * w ^ 2)
    (hC : (q 1 + q (-1)) / 2 - q 0 ≤ 0) {K τ' l a b Y : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ')
    (haY : a ≤ Y) (hYb : Y ≤ b) (hw : 0 < τ' + l - b) :
    min (q a + K * (τ' * (l - a) / (τ' + l - a))) (q b + K * (τ' * (l - b) / (τ' + l - b)))
      ≤ q Y + K * (τ' * (l - Y) / (τ' + l - Y)) := by
  rcases (haY.trans hYb).eq_or_lt with heq | hlt
  · have : Y = a := le_antisymm (heq ▸ hYb) haY
    rw [this]; exact min_le_left _ _
  set θ := (Y - a) / (b - a) with hθ
  have hd : 0 < b - a := sub_pos.2 hlt
  have h0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have h1 : θ ≤ 1 := by rw [hθ, div_le_one hd]; linarith
  have hY : Y = (1 - θ) * a + θ * b := by rw [hθ]; field_simp; ring
  -- the rational part
  have ra : 0 < τ' + l - a := by linarith
  have rY : 0 < τ' + l - Y := by linarith
  have er : ∀ w, 0 < τ' + l - w → τ' * (l - w) / (τ' + l - w) = τ' - τ' ^ 2 / (τ' + l - w) := by
    intro w hw; field_simp; ring
  have hwY : τ' + l - Y = (1 - θ) * (τ' + l - a) + θ * (τ' + l - b) := by rw [hY]; ring
  have hinv := inv_convex ra hw h0 h1
  rw [← hwY] at hinv
  have hr : (1 - θ) * (τ' * (l - a) / (τ' + l - a)) + θ * (τ' * (l - b) / (τ' + l - b))
      ≤ τ' * (l - Y) / (τ' + l - Y) := by
    rw [er a ra, er b hw, er Y rY]
    have e1 : τ' ^ 2 / (τ' + l - Y) = τ' ^ 2 * (1 / (τ' + l - Y)) := by ring
    have e2 : (1 - θ) * (τ' - τ' ^ 2 / (τ' + l - a)) + θ * (τ' - τ' ^ 2 / (τ' + l - b))
        = τ' - τ' ^ 2 * ((1 - θ) / (τ' + l - a) + θ / (τ' + l - b)) := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg τ')]
  -- the quadratic part
  have hqq : (1 - θ) * q a + θ * q b ≤ q Y := by
    rw [hq Y, hq a, hq b, hY]
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (b - a))]
  set Fa := q a + K * (τ' * (l - a) / (τ' + l - a))
  set Fb := q b + K * (τ' * (l - b) / (τ' + l - b))
  have hm1 : min Fa Fb ≤ Fa := min_le_left _ _
  have hm2 : min Fa Fb ≤ Fb := min_le_right _ _
  have : (1 - θ) * Fa + θ * Fb ≤ q Y + K * (τ' * (l - Y) / (τ' + l - Y)) := by
    have := mul_le_mul_of_nonneg_left hr hK
    simp only [Fa, Fb]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hm2 h0]

end

end Papers.turan_poisson_insertion.S7
