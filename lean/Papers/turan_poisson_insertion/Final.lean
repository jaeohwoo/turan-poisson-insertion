/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Main
public import Papers.turan_poisson_insertion.Finite

/-!
# Theorem 1.1 in finite form (Corollary 9.1)

For `r = ℓ + 1 ≥ 3`, every `r`-uniform hypergraph on `n` vertices with independence number at
most `a` (every `(a+1)`-set of vertices contains an edge), `a ≥ ℓ`, has at least
`n^r / r! · (ℓ!/((1 - ε_r) a^ℓ) - 1 + (n)_r / n^r)` edges, where
`ε_r = (4r)^{-6(r-1)} / (8 (r-1)!)`. Letting `n → ∞` gives `t(a+1, r) ≥ ℓ!/((1 - ε_r) a^ℓ)`.
-/

namespace Papers.turan_poisson_insertion

public section

/-- **Theorem 1.1, finite form** (Corollary 9.1 of the manuscript). -/
theorem theorem_1_1_finite (ℓ a n : ℕ) (hℓ : 2 ≤ ℓ) (hℓa : ℓ ≤ a) (hn : 0 < n)
    (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = ℓ + 1)
    (hind : ∀ S : Finset (Fin n), S.card = a + 1 → ∃ e ∈ H, e ⊆ S) :
    (H.card : ℝ) ≥ (n : ℝ) ^ (ℓ + 1) / (ℓ + 1).factorial *
      ((ℓ.factorial : ℝ) / (1 - ((1 / (4 * ((ℓ : ℝ) + 1))) ^ 6) ^ ℓ / (8 * ℓ.factorial))
          / (a : ℝ) ^ ℓ
        - 1 + (n.descFactorial (ℓ + 1) : ℝ) / (n : ℝ) ^ (ℓ + 1)) :=
  corollary_9_1 ℓ a n _
    (fun _ _ _ W x hdiag hx hsum hreg => main_theorem hℓ hdiag hx hsum hreg)
    H hH hind hℓa (by omega) hn

end

end Papers.turan_poisson_insertion
