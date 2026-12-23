/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.MergeInputs

/-!
# Sections 5–8 assembled: the triple constant and Theorem 8.1 without hypotheses

* `triple_constant_full`: for every regular triple pattern, `A²p ≥ 2/(1 - 0.04248)`,
  i.e. `A²p/6 ≥ 12500/35907` (`triple_constant_full'`);
* `theorem_1_1_finite_triples_full`: Theorem 1.1 for `r = 3` in finite form with
  `ε₃ = 0.04248`;
* `theorem_8_1_full`: Theorem 8.1 (`A²p/6 > 0.4` under either condition).

The only hypotheses are those of the theorems in the paper. Corollary 8.5
(`S8.cor_8_5_tendsto`, `S8.cor_8_5_liminf`) does not use §5 and is proved in `S8Dilute.lean`.
-/

namespace Papers.turan_poisson_insertion.Merge

open Finset Papers.turan_poisson_insertion

public section

/-- **The triple-system constant**: for every regular triple pattern,
`A² p ≥ 2/(1 - 0.04248)`. -/
theorem triple_constant_full {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop}
    {x : X → ℝ} (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) :
    (2 : ℝ) / (1 - 0.04248) ≤ (Amax 2 W : ℝ) ^ 2 * pmass 2 W x := by
  have hp : 0 < pmass 2 W x := pmass_pos hdiag hx hsum
  exact S7.triple_constant hdiag hx hsum
    (s7inputs hdiag hx hsum hreg (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le))

/-- The triple constant in the form `A² p / 6 ≥ 12500/35907`. -/
theorem triple_constant_full' {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop}
    {x : X → ℝ} (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) :
    (12500 : ℝ) / 35907 ≤ (Amax 2 W : ℝ) ^ 2 * pmass 2 W x / 6 := by
  have hp : 0 < pmass 2 W x := pmass_pos hdiag hx hsum
  exact S7.triple_constant' hdiag hx hsum
    (s7inputs hdiag hx hsum hreg (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le))

/-- **Theorem 1.1 for `r = 3` in finite form**, with `ε₃ = 0.04248`: for `2 ≤ a`, `0 < n`, a
`3`-uniform `H` on `Fin n` in which every `(a+1)`-set contains an edge satisfies
`|H| ≥ n³/3! · (2/((1 - 0.04248) a²) - 1 + (n)₃/n³)`. -/
theorem theorem_1_1_finite_triples_full (a n : ℕ) (ha : 2 ≤ a) (hn : 0 < n)
    (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = 3)
    (hind : ∀ S : Finset (Fin n), S.card = a + 1 → ∃ e ∈ H, e ⊆ S) :
    (H.card : ℝ) ≥ (n : ℝ) ^ 3 / (Nat.factorial 3) *
      ((2 : ℝ) / (1 - 0.04248) / (a : ℝ) ^ 2 - 1 + (n.descFactorial 3 : ℝ) / (n : ℝ) ^ 3) :=
  S7.theorem_1_1_finite_triples
    (fun _ _ _ W x hdiag hx hsum hreg => by
      have hp : 0 < pmass 2 W x := pmass_pos hdiag hx hsum
      exact ⟨_, s7inputs hdiag hx hsum hreg (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le)⟩)
    a n ha hn H hH hind

/-- **Theorem 8.1**: for a regular triple pattern with `h² = p`, if `Λ ≤ 10⁻⁴` or
`E* exp(-(1/2) e^{-1/8} k(a,b)) ≤ 0.694`, then `A² p / 6 > 0.4`. -/
theorem theorem_8_1_full {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop}
    {x : X → ℝ} {h : ℝ} (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)
    (hcond : S8.Lam W x h ≤ 1 / 10000 ∨
      S8.Estar W x (fun a b => Real.exp (-(1 / 2 * Real.exp (-1 / 8) * S8.kt W x h a b)))
        ≤ 0.694) :
    (0.4 : ℝ) < (Amax 2 W : ℝ) ^ 2 * pmass 2 W x / 6 :=
  S8.thm_8_1 hdiag hx hsum hreg hh hhp (zab_S8 hdiag hx hreg hh hhp) hcond

end

end Papers.turan_poisson_insertion.Merge
