/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Lemma32

/-!
# Section 6: the residual and statistics orthogonal to affine functions of `N`

For a finite set `S` of lists and the Gibbs list at activity `z`, put
`V_res = Var U - Cov(N, U)² / Var N` (as in `VresF`). This file proves, for any functions
`U` and `S` of the list:

* `vres_isLeast_affine`: `V_res = min_{α, ξ} E[(U - α - ξ N)²]`;
* `expect_mul_condN`, `vres_decomp`: with `E[U | N]` the conditional expectation given the
  length, `V_res = E Var(U | N) + min_{α, ξ} E[(E[U | N] - α - ξ N)²]`;
* `vres_ge_cs`: if `E S = E[N S] = 0` and `E[S²] > 0`, then `V_res ≥ (E[U S])² / E[S²]`;
* `vres_quadratic`: if `E S = E[N S] = 0`, then for every real `η` and `z > 0`,
  `z V_res ≥ -2 η E[S U] - η² E[S²] / z` (the quadratic form used in Corollary 6.2).
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X]
variable (S : Finset (X → ℕ)) (x : X → ℝ) (z : ℝ)

/-- The residual `Var U - Cov(N,U)² / Var N`. -/
@[expose] noncomputable def vres (U : (X → ℕ) → ℝ) : ℝ :=
  var S x z U - cov S x z lenR U ^ 2 / var S x z lenR

/-- The conditional expectation of `U` given the length `N`. -/
@[expose] noncomputable def condN (U : (X → ℕ) → ℝ) (n : X → ℕ) : ℝ :=
  (∑ m ∈ S.filter (fun m => len m = len n), wt z x m * U m)
    / ∑ m ∈ S.filter (fun m => len m = len n), wt z x m

variable {S x z}

section general

variable (hz : 0 ≤ z) (hx : ∀ i, 0 ≤ x i) (hZ : 0 < partition S x z)
include hz hx hZ

omit hz hx in
/-- `E[(U - α - ξ N)²] = Var(U - ξ N) + (E[U - ξ N] - α)²`. -/
theorem expect_sq_affine (U : (X → ℕ) → ℝ) (α ξ : ℝ) :
    expect S x z (fun n => (U n - α - ξ * lenR n) ^ 2)
      = var S x z (fun n => U n - ξ * lenR n)
        + (expect S x z (fun n => U n - ξ * lenR n) - α) ^ 2 := by
  set V := fun n => U n - ξ * lenR n
  set m := expect S x z V
  have e : expect S x z (fun n => (U n - α - ξ * lenR n) ^ 2)
      = expect S x z (fun n => 1 * (V n * V n) + (-2 * α) * V n + α ^ 2 * 1) :=
    expect_congr fun n _ => by simp only [V]; ring
  rw [e, expect_comb, expect_const 1 hZ.ne']
  unfold var cov
  ring

omit hz hx in
/-- `V_res = min_{α, ξ} E[(U - α - ξ N)²]`. -/
theorem vres_isLeast_affine (hN : 0 < var S x z lenR) (U : (X → ℕ) → ℝ) :
    IsLeast (Set.range fun p : ℝ × ℝ => expect S x z (fun n => (U n - p.1 - p.2 * lenR n) ^ 2))
      (vres S x z U) := by
  obtain ⟨hmin, heq⟩ := regression_min (var S x z lenR) (cov S x z lenR U) (var S x z U) hN
  set ξ₀ := cov S x z lenR U / var S x z lenR
  refine ⟨⟨(expect S x z (fun n => U n - ξ₀ * lenR n), ξ₀), ?_⟩, ?_⟩
  · simp only
    rw [expect_sq_affine hZ, var_sub_smul, sub_self]
    unfold vres
    rw [← heq]
    ring
  · rintro _ ⟨⟨α, ξ⟩, rfl⟩
    simp only
    rw [expect_sq_affine hZ, var_sub_smul]
    have := hmin ξ
    unfold vres
    nlinarith [sq_nonneg (expect S x z (fun n => U n - ξ * lenR n) - α)]

omit hZ in
/-- Orthogonality of `U - E[U | N]` to every function of `N`. -/
theorem expect_mul_condN (U : (X → ℕ) → ℝ) (g : ℕ → ℝ) :
    expect S x z (fun n => (U n - condN S x z U n) * g (len n)) = 0 := by
  unfold expect
  rw [div_eq_zero_iff]
  left
  rw [← Finset.sum_fiberwise_of_maps_to (g := len) (t := S.image len)
    (fun n hn => Finset.mem_image_of_mem len hn)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hc : ∀ n ∈ S.filter (fun n => len n = k), condN S x z U n
      = (∑ m ∈ S.filter (fun m => len m = k), wt z x m * U m)
        / ∑ m ∈ S.filter (fun m => len m = k), wt z x m := by
    intro n hn
    rw [Finset.mem_filter] at hn
    unfold condN
    rw [hn.2]
  set A := ∑ m ∈ S.filter (fun m => len m = k), wt z x m * U m
  set B := ∑ m ∈ S.filter (fun m => len m = k), wt z x m
  have e : ∑ n ∈ S.filter (fun n => len n = k),
      wt z x n * ((U n - condN S x z U n) * g (len n)) = g k * A - g k * (A / B) * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hc n hn]
    rw [Finset.mem_filter] at hn
    rw [hn.2]
    ring
  rw [e]
  rcases eq_or_ne B 0 with hB | hB
  · have hw : ∀ m ∈ S.filter (fun m => len m = k), wt z x m = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ => wt_nonneg hz hx m).1 hB
    have hA : A = 0 := Finset.sum_eq_zero fun m hm => by rw [hw m hm, zero_mul]
    rw [hA]; ring
  · rw [mul_assoc, div_mul_cancel₀ _ hB]; ring

omit hZ in
/-- The Pythagorean identity `E[(U - φ(N))²] = E[(U - E[U|N])²] + E[(E[U|N] - φ(N))²]`. -/
theorem expect_sq_condN (U : (X → ℕ) → ℝ) (φ : ℕ → ℝ) :
    expect S x z (fun n => (U n - φ (len n)) ^ 2)
      = expect S x z (fun n => (U n - condN S x z U n) ^ 2)
        + expect S x z (fun n => (condN S x z U n - φ (len n)) ^ 2) := by
  -- `E[U | N]` is a function of `N`
  have hcf : ∃ c : ℕ → ℝ, ∀ n, condN S x z U n = c (len n) := by
    refine ⟨fun k => (∑ m ∈ S.filter (fun m => len m = k), wt z x m * U m)
      / ∑ m ∈ S.filter (fun m => len m = k), wt z x m, fun n => rfl⟩
  obtain ⟨c, hc⟩ := hcf
  have horth := expect_mul_condN (S := S) hz hx U (fun k => c k - φ k)
  have e : expect S x z (fun n => (U n - φ (len n)) ^ 2)
      = expect S x z (fun n => 1 * (U n - condN S x z U n) ^ 2
          + 2 * ((U n - condN S x z U n) * (c (len n) - φ (len n)))
          + 1 * (condN S x z U n - φ (len n)) ^ 2) :=
    expect_congr fun n _ => by rw [hc n]; ring
  rw [e, expect_comb, horth]
  ring

/-- The decomposition of the residual:
`V_res = E Var(U | N) + min_{α, ξ} E[(E[U | N] - α - ξ N)²]`. -/
theorem vres_decomp (hN : 0 < var S x z lenR) (U : (X → ℕ) → ℝ) :
    IsLeast (Set.range fun p : ℝ × ℝ =>
        expect S x z (fun n => (condN S x z U n - p.1 - p.2 * lenR n) ^ 2))
      (vres S x z U - expect S x z (fun n => (U n - condN S x z U n) ^ 2)) := by
  have key : ∀ p : ℝ × ℝ, expect S x z (fun n => (U n - p.1 - p.2 * lenR n) ^ 2)
      = expect S x z (fun n => (U n - condN S x z U n) ^ 2)
        + expect S x z (fun n => (condN S x z U n - p.1 - p.2 * lenR n) ^ 2) := by
    intro p
    have := expect_sq_condN (S := S) hz hx U (fun k => p.1 + p.2 * (k : ℝ))
    simp only [lenR]
    simpa [sub_sub] using this
  obtain ⟨⟨p₀, hp₀⟩, hlow⟩ := vres_isLeast_affine hZ hN U
  refine ⟨⟨p₀, ?_⟩, ?_⟩
  · simp only at hp₀ ⊢
    rw [← hp₀, key]; ring
  · rintro _ ⟨p, rfl⟩
    have := hlow ⟨p, rfl⟩
    simp only at this ⊢
    rw [key] at this
    linarith

omit hz hx hZ in
/-- If `E S = E[N S] = 0`, then `E[(U - α - ξ N) S] = E[U S]`. -/
theorem expect_affine_mul (U Sf : (X → ℕ) → ℝ) (hS0 : expect S x z Sf = 0)
    (hS1 : expect S x z (fun n => lenR n * Sf n) = 0) (α ξ : ℝ) :
    expect S x z (fun n => (U n - α - ξ * lenR n) * Sf n)
      = expect S x z (fun n => U n * Sf n) := by
  have e : expect S x z (fun n => (U n - α - ξ * lenR n) * Sf n)
      = expect S x z (fun n => 1 * (U n * Sf n) + (-α) * Sf n + (-ξ) * (lenR n * Sf n)) :=
    expect_congr fun n _ => by ring
  rw [e, expect_comb, hS0, hS1]
  ring

/-- **The quadratic bound.** If `E S = E[N S] = 0` and `z > 0`, then for every real `η`,
`z V_res ≥ -2 η E[S U] - η² E[S²] / z`. -/
theorem vres_quadratic (hz' : 0 < z) (hN : 0 < var S x z lenR) (U Sf : (X → ℕ) → ℝ)
    (hS0 : expect S x z Sf = 0) (hS1 : expect S x z (fun n => lenR n * Sf n) = 0) (η : ℝ) :
    -2 * η * expect S x z (fun n => Sf n * U n)
        - η ^ 2 * expect S x z (fun n => Sf n ^ 2) / z ≤ z * vres S x z U := by
  obtain ⟨⟨⟨α, ξ⟩, hp⟩, -⟩ := vres_isLeast_affine hZ hN U
  simp only at hp
  set c := η / z
  have h0 : 0 ≤ expect S x z (fun n => (U n - α - ξ * lenR n + c * Sf n) ^ 2) :=
    expect_nonneg hz hx hZ fun n _ => sq_nonneg _
  have e : expect S x z (fun n => (U n - α - ξ * lenR n + c * Sf n) ^ 2)
      = expect S x z (fun n => 1 * (U n - α - ξ * lenR n) ^ 2
          + (2 * c) * ((U n - α - ξ * lenR n) * Sf n) + c ^ 2 * (Sf n ^ 2)) :=
    expect_congr fun n _ => by ring
  rw [e, expect_comb, expect_affine_mul U Sf hS0 hS1, hp] at h0
  have e2 : expect S x z (fun n => Sf n * U n) = expect S x z (fun n => U n * Sf n) :=
    expect_congr fun n _ => by ring
  rw [e2]
  have hzc : z * c = η := by simp only [c]; field_simp
  have : 0 ≤ z * (1 * vres S x z U + 2 * c * expect S x z (fun n => U n * Sf n)
      + c ^ 2 * expect S x z (fun n => Sf n ^ 2)) := mul_nonneg hz h0
  have e3 : z * (1 * vres S x z U + 2 * c * expect S x z (fun n => U n * Sf n)
      + c ^ 2 * expect S x z (fun n => Sf n ^ 2))
      = z * vres S x z U + 2 * η * expect S x z (fun n => U n * Sf n)
        + η ^ 2 * expect S x z (fun n => Sf n ^ 2) / z := by
    simp only [c]; field_simp
  linarith

/-- **The Cauchy–Schwarz bound.** If `E S = E[N S] = 0` and `E[S²] > 0`, then
`V_res ≥ (E[U S])² / E[S²]`. -/
theorem vres_ge_cs (hN : 0 < var S x z lenR) (U Sf : (X → ℕ) → ℝ)
    (hS0 : expect S x z Sf = 0) (hS1 : expect S x z (fun n => lenR n * Sf n) = 0)
    (hS2 : 0 < expect S x z (fun n => Sf n ^ 2)) :
    expect S x z (fun n => U n * Sf n) ^ 2 / expect S x z (fun n => Sf n ^ 2)
      ≤ vres S x z U := by
  obtain ⟨⟨⟨α, ξ⟩, hp⟩, -⟩ := vres_isLeast_affine hZ hN U
  simp only at hp
  set A := expect S x z (fun n => U n * Sf n)
  set B := expect S x z (fun n => Sf n ^ 2)
  -- `0 ≤ E[(U - α - ξ N - c S)²]` with `c = A / B`
  set c := A / B
  have h0 : 0 ≤ expect S x z (fun n => (U n - α - ξ * lenR n - c * Sf n) ^ 2) :=
    expect_nonneg hz hx hZ fun n _ => sq_nonneg _
  have e : expect S x z (fun n => (U n - α - ξ * lenR n - c * Sf n) ^ 2)
      = expect S x z (fun n => 1 * (U n - α - ξ * lenR n) ^ 2
          + (-2 * c) * ((U n - α - ξ * lenR n) * Sf n) + c ^ 2 * (Sf n ^ 2)) :=
    expect_congr fun n _ => by ring
  rw [e, expect_comb, expect_affine_mul U Sf hS0 hS1, hp] at h0
  have e2 : 1 * vres S x z U + -2 * c * A + c ^ 2 * B = vres S x z U - A ^ 2 / B := by
    simp only [c]; field_simp; ring
  rw [e2] at h0
  linarith

end general

/-! ### The Gibbs list of a pattern -/

variable [DecidableEq X] {ℓ : ℕ} {W : (X → ℕ) → Prop} {h t : ℝ}

theorem VresF_eq_vres (x : X → ℝ) :
    VresF ℓ W x h t = vres (lists ℓ W) x (t / h) (ins (lists ℓ W) x) := rfl

end

end S6

end Papers.turan_poisson_insertion
