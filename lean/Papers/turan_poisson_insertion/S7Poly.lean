/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Exact polynomial arithmetic over `ℚ` and truncated exponential series (§7.3, App. A.1)

Polynomials are coefficient lists `[a₀, a₁, …]` over `ℚ`. We define addition, scalar
multiplication and multiplication (computable, kernel-reducible), the truncated exponential
`E_n(q(t)) = ∑_{j ≤ n} q(t)^j / j!` of a polynomial `q`, and exact integration over an interval.
The real semantics `pevalR` is compatible with all operations, and
`∫_l^h pevalR P = integQ P l h` (`integral_pevalR`).

The analytic input is the alternating Taylor bound for the exponential:
`E_n(-y) ≤ e^{-y}` for odd `n` and `e^{-y} ≤ E_n(-y)` for even `n`, for `y ≥ 0`
(`etay_neg_le_exp`, `exp_le_etay_neg`), and `1 - y ≤ E_n(-y)` for odd `n` and `0 ≤ y ≤ 1`.
-/

namespace Papers.turan_poisson_insertion.S7

open Finset intervalIntegral MeasureTheory Set

public section

/-! ### Polynomials over `ℚ` -/

/-- Coefficientwise addition. -/
@[expose] def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple. -/
@[expose] def psmul (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (c * a) :: psmul c p

/-- Product. -/
@[expose] def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- Multiplication by `t^j`. -/
@[expose] def pshift : ℕ → List ℚ → List ℚ
  | 0, p => p
  | j + 1, p => 0 :: pshift j p

/-- Horner scheme: `hexp q m k = ∑_{j ≤ k} m! q^j / (m + j)!`, computed as
`1 + q/(m+1) · hexp q (m+1) (k-1)`; every intermediate result is used once. -/
@[expose] def hexp (q : List ℚ) : ℕ → ℕ → List ℚ
  | _, 0 => [1]
  | m, k + 1 => padd [1] (psmul (1 / ((m : ℚ) + 1)) (pmul (hexp q (m + 1) k) q))

/-- The polynomial `E_n(q) = ∑_{j ≤ n} q^j / j!`. -/
@[expose] def pexp (q : List ℚ) (n : ℕ) : List ℚ := hexp q 0 n

/-- Exact integral over `[l, h]` of `t^j · P(t)`, with `hp = h^(j+1)`, `lp = l^(j+1)`. -/
@[expose] def integAux (l h : ℚ) : ℕ → ℚ → ℚ → List ℚ → ℚ
  | _, _, _, [] => 0
  | j, hp, lp, a :: p => a * (hp - lp) / ((j : ℚ) + 1) + integAux l h (j + 1) (hp * h) (lp * l) p

/-- Exact integral `∫_l^h P`. -/
@[expose] def integQ (P : List ℚ) (l h : ℚ) : ℚ := integAux l h 0 h l P

/-- Horner evaluation over `ℚ`. -/
@[expose] def pevalQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, t => a + t * pevalQ p t

/-- Real evaluation of a rational polynomial. -/
@[expose] noncomputable def pevalR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, t => (a : ℝ) + t * pevalR p t

@[simp] theorem pevalR_nil (t : ℝ) : pevalR [] t = 0 := rfl

@[simp] theorem pevalR_cons (a : ℚ) (p : List ℚ) (t : ℝ) :
    pevalR (a :: p) t = (a : ℝ) + t * pevalR p t := rfl

theorem pevalR_padd (p q : List ℚ) (t : ℝ) :
    pevalR (padd p q) t = pevalR p t + pevalR q t := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp only [padd, pevalR_cons, ih]; push_cast; ring

theorem pevalR_psmul (c : ℚ) (p : List ℚ) (t : ℝ) :
    pevalR (psmul c p) t = c * pevalR p t := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih => simp only [psmul, pevalR_cons, ih]; push_cast; ring

theorem pevalR_pmul (p q : List ℚ) (t : ℝ) :
    pevalR (pmul p q) t = pevalR p t * pevalR q t := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    simp only [pmul, pevalR_padd, pevalR_psmul, pevalR_cons, ih]; push_cast; ring

theorem pevalR_pshift (j : ℕ) (p : List ℚ) (t : ℝ) :
    pevalR (pshift j p) t = t ^ j * pevalR p t := by
  induction j with
  | zero => simp [pshift]
  | succ j ih => simp only [pshift, pevalR_cons, ih]; push_cast; ring

theorem pevalQ_cast (p : List ℚ) (t : ℚ) : ((pevalQ p t : ℚ) : ℝ) = pevalR p t := by
  induction p with
  | nil => simp [pevalQ]
  | cons a p ih => simp only [pevalQ, pevalR_cons, ← ih]; push_cast; ring

theorem continuous_pevalR (p : List ℚ) : Continuous (pevalR p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    have : pevalR (a :: p) = fun t => (a : ℝ) + t * pevalR p t := rfl
    rw [this]; fun_prop

/-! ### Truncated exponential series -/

/-- `E_n(y) = ∑_{j ≤ n} y^j / j!`. -/
@[expose] noncomputable def etay (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), y ^ j / (j.factorial : ℝ)

theorem hexp_eval (q : List ℚ) (t : ℝ) (k : ℕ) : ∀ m : ℕ,
    pevalR (hexp q m k) t
      = ∑ j ∈ range (k + 1), pevalR q t ^ j * (m.factorial : ℝ) / ((m + j).factorial : ℝ) := by
  induction k with
  | zero =>
    intro m
    have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    simp [hexp, this]
  | succ k ih =>
    intro m
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    simp only [hexp, pevalR_padd, pevalR_psmul, pevalR_pmul, ih (m + 1)]
    rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_mul, Finset.mul_sum]
    simp only [pevalR_cons, pevalR_nil, mul_zero, add_zero, Rat.cast_one, pow_zero,
      one_mul, div_self hm]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show m + (j + 1) = m + 1 + j by ring, Nat.factorial_succ m]
    push_cast
    field_simp
    ring

theorem pevalR_pexp (q : List ℚ) (n : ℕ) (t : ℝ) :
    pevalR (pexp q n) t = etay n (pevalR q t) := by
  unfold pexp etay
  rw [hexp_eval]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem etay_succ (n : ℕ) (y : ℝ) :
    etay (n + 1) y = etay n y + y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  unfold etay
  rw [Finset.sum_range_succ]

theorem hasDerivAt_etay (n : ℕ) (y : ℝ) : HasDerivAt (etay (n + 1)) (etay n y) y := by
  induction n generalizing y with
  | zero =>
    have : etay 1 = fun y => 1 + y := by
      funext y; simp [etay, Finset.sum_range_succ]
    rw [this]
    simpa [etay] using (hasDerivAt_id y).const_add 1
  | succ n ih =>
    have e : etay (n + 1 + 1)
        = fun y => etay (n + 1) y + y ^ (n + 2) / ((n + 2).factorial : ℝ) := by
      funext y; exact etay_succ (n + 1) y
    rw [e]
    have hm : HasDerivAt (fun y : ℝ => y ^ (n + 2) / ((n + 2).factorial : ℝ))
        (y ^ (n + 1) / ((n + 1).factorial : ℝ)) y := by
      have := ((hasDerivAt_pow (n + 2) y).div_const ((n + 2).factorial : ℝ))
      convert this using 1
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
      ring
    have := (ih y).add hm
    rwa [← etay_succ] at this

/-- Alternating Taylor bounds: for `y ≥ 0`, `e^{-y} ≤ E_n(-y)` if `n` is even and
`E_n(-y) ≤ e^{-y}` if `n` is odd. -/
theorem etay_alt (n : ℕ) :
    ∀ y : ℝ, 0 ≤ y →
      (n % 2 = 0 → Real.exp (-y) ≤ etay n (-y)) ∧ (n % 2 = 1 → etay n (-y) ≤ Real.exp (-y)) := by
  induction n with
  | zero =>
    intro y hy
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    simp only [etay, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    rw [Real.exp_le_one_iff]; linarith
  | succ n ih =>
    intro y hy
    -- F(y) = E_{n+1}(-y) - e^{-y}, F' = -E_n(-y) + e^{-y}
    set F : ℝ → ℝ := fun y => etay (n + 1) (-y) - Real.exp (-y) with hF
    have hder : ∀ u, HasDerivAt F (-etay n (-u) + Real.exp (-u)) u := by
      intro u
      have h1 := (hasDerivAt_etay n (-u)).comp u (hasDerivAt_neg u)
      have h2 := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      have e : F = etay (n + 1) ∘ Neg.neg - Real.exp ∘ Neg.neg := by
        funext v; simp [hF]
      rw [e]
      convert h1.sub h2 using 1
      ring
    have hcont : Continuous F := by
      rw [continuous_iff_continuousAt]; exact fun u => (hder u).continuousAt
    have hF0 : F 0 = 0 := by simp [hF, etay, Finset.sum_range_succ']
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · -- n even: F' ≤ 0, so F ≤ 0
      have hanti : AntitoneOn F (Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn
          (fun u _ => (hder u).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [interior_Ici] at hu
        rw [(hder u).deriv]
        have := (ih u (le_of_lt hu)).1 hn
        linarith
      have := hanti (Set.self_mem_Ici) (show y ∈ Ici (0 : ℝ) from hy) hy
      refine ⟨fun h => by omega, fun _ => ?_⟩
      simp only [hF] at this hF0
      linarith
    · have hmono : MonotoneOn F (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          (fun u _ => (hder u).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        rw [interior_Ici] at hu
        rw [(hder u).deriv]
        have := (ih u (le_of_lt hu)).2 hn
        linarith
      have := hmono (Set.self_mem_Ici) (show y ∈ Ici (0 : ℝ) from hy) hy
      refine ⟨fun _ => ?_, fun h => by omega⟩
      simp only [hF] at this hF0
      linarith

theorem etay_neg_le_exp {n : ℕ} (hn : n % 2 = 1) {y : ℝ} (hy : 0 ≤ y) :
    etay n (-y) ≤ Real.exp (-y) := (etay_alt n y hy).2 hn

theorem exp_le_etay_neg {n : ℕ} (hn : n % 2 = 0) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ etay n (-y) := (etay_alt n y hy).1 hn

/-- For odd `n` and `0 ≤ y ≤ 1`, `1 - y ≤ E_n(-y)`. -/
theorem one_sub_le_etay (m : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - y ≤ etay (2 * m + 1) (-y) := by
  induction m with
  | zero => simp [etay, Finset.sum_range_succ]
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by ring
    rw [e, etay_succ, etay_succ]
    have hpos : 0 ≤ (-y) ^ (2 * m + 1 + 1) / ((2 * m + 1 + 1).factorial : ℝ)
        + (-y) ^ (2 * m + 1 + 1 + 1) / ((2 * m + 1 + 1 + 1).factorial : ℝ) := by
      have h1 : (-y) ^ (2 * m + 1 + 1) = y ^ (2 * m + 2) := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, pow_mul, neg_sq]
      have h2 : (-y) ^ (2 * m + 1 + 1 + 1) = -(y ^ (2 * m + 2) * y) := by
        rw [pow_succ, h1]; ring
      rw [h1, h2, Nat.factorial_succ (2 * m + 1 + 1)]
      have hf : (0 : ℝ) < ((2 * m + 1 + 1).factorial : ℝ) := by positivity
      have hyp : 0 ≤ y ^ (2 * m + 2) := pow_nonneg hy _
      push_cast
      rw [div_add_div _ _ hf.ne' (by positivity), div_nonneg_iff]
      left
      refine ⟨?_, by positivity⟩
      have : y ≤ ((2 * m + 1 + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      nlinarith [mul_nonneg hyp hf.le]
    linarith

/-! ### Exact integration -/

theorem intervalIntegrable_pevalR (p : List ℚ) (l h : ℝ) :
    IntervalIntegrable (pevalR p) volume l h :=
  (continuous_pevalR p).intervalIntegrable l h

theorem integral_pow_mul_pevalR (l h : ℚ) (p : List ℚ) :
    ∀ (j : ℕ) (hp lp : ℚ), hp = h ^ (j + 1) → lp = l ^ (j + 1) →
      ∫ t in (l : ℝ)..(h : ℝ), t ^ j * pevalR p t = (integAux l h j hp lp p : ℝ) := by
  induction p with
  | nil => intro j hp lp _ _; simp [integAux]
  | cons a p ih =>
    intro j hp lp hhp hlp
    have e : (fun t : ℝ => t ^ j * pevalR (a :: p) t)
        = fun t => (a : ℝ) * t ^ j + t ^ (j + 1) * pevalR p t := by
      funext t; simp only [pevalR_cons]; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
      ih (j + 1) (hp * h) (lp * l) (by rw [hhp]; ring) (by rw [hlp]; ring)]
    · simp only [integAux, hhp, hlp]
      push_cast
      ring
    · exact ((continuous_const.mul (continuous_pow j))).intervalIntegrable _ _
    · exact ((continuous_pow (j + 1)).mul (continuous_pevalR p)).intervalIntegrable _ _

theorem integral_pevalR (P : List ℚ) (l h : ℚ) :
    ∫ t in (l : ℝ)..(h : ℝ), pevalR P t = (integQ P l h : ℝ) := by
  have := integral_pow_mul_pevalR l h P 0 h l (by ring) (by ring)
  simpa [integQ] using this

end

end Papers.turan_poisson_insertion.S7
