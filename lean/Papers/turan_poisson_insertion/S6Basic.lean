/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Loss

/-!
# Section 6: triple patterns, pair codegrees and the Palm law

Throughout `ℓ = 2`. For labels `a, b, c` the triple `tri a b c = e_a + e_b + e_c` is a count
vector of length three and `Wt a b c = W(a, b, c) ∈ {0, 1}`. We define

* `K a b = ∫ W(a, b, c) dc`, the pair codegree, and `k = K / h`;
* `f = min(k, τ)`;
* the Palm expectation `E* g = p⁻¹ ∫∫∫ W(a,b,c) g(a,b,c)` over edges;
* for a Palm edge `(a, b, c)` with pairs `(a,b), (a,c), (b,c)`:
  `Y = ∑ fᵢ`, `σ = ∑ kᵢ`, `δ = ∑ (fᵢ - fᵢ²/kᵢ)`, `H = ∑ fᵢ (σ - kᵢ)`;
* `λ = E* f(a,b)`, `Q₂ = (1/3) E* ∑_{i<j} fᵢ fⱼ`, `u_t`, `v_t` and `Θ_t`.

Main results: the exchangeability of `E*` (`palm_swap12`, `palm_swap23`), the pair identity
`∫∫ g = h E*[g/k]` (`sum_pair_eq_palm`), and the identities of the text for `Q₂` and for
`∑ fᵢ³/kᵢ`, `∑ fᵢ²/kᵢ`.
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ) (h τ : ℝ)

/-- The count vector of the triple `(a, b, c)`. -/
@[expose] def tri (a b c : X) : X → ℕ := unit a + unit b + unit c

/-- `W(a, b, c)` as a real number. -/
@[expose] noncomputable def Wt (a b c : X) : ℝ := Wi W (tri a b c)

/-- The pair codegree `K(a, b) = ∫ W(a, b, c) dc`. -/
@[expose] noncomputable def K (a b : X) : ℝ := ∑ c, x c * Wt W a b c

/-- The normalized pair codegree `k = K / h`. -/
@[expose] noncomputable def kk (a b : X) : ℝ := K W x a b / h

/-- `f = min(k, τ)`. -/
@[expose] noncomputable def ff (a b : X) : ℝ := min (kk W x h a b) τ

/-- The Palm expectation over edges: `E* g = p⁻¹ ∑ x_a x_b x_c W(a,b,c) g(a,b,c)`. -/
@[expose] noncomputable def palm (g : X → X → X → ℝ) : ℝ :=
  (∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c * g a b c) / pmass 2 W x

/-- `Y = f(a,b) + f(a,c) + f(b,c)`. -/
@[expose] noncomputable def Ysum (a b c : X) : ℝ :=
  ff W x h τ a b + ff W x h τ a c + ff W x h τ b c

/-- `σ = k(a,b) + k(a,c) + k(b,c)`. -/
@[expose] noncomputable def sig (a b c : X) : ℝ := kk W x h a b + kk W x h a c + kk W x h b c

/-- `f - f²/k` for one pair (with `0/0 = 0`). -/
@[expose] noncomputable def dpair (a b : X) : ℝ :=
  ff W x h τ a b - ff W x h τ a b ^ 2 / kk W x h a b

/-- `δ = ∑ᵢ (fᵢ - fᵢ²/kᵢ)`. -/
@[expose] noncomputable def delta (a b c : X) : ℝ :=
  dpair W x h τ a b + dpair W x h τ a c + dpair W x h τ b c

/-- `∑ᵢ fᵢ²`. -/
@[expose] noncomputable def sumsq (a b c : X) : ℝ :=
  ff W x h τ a b ^ 2 + ff W x h τ a c ^ 2 + ff W x h τ b c ^ 2

/-- `H = ∑ᵢ fᵢ (σ - kᵢ)`. -/
@[expose] noncomputable def Hsum (a b c : X) : ℝ :=
  ff W x h τ a b * (sig W x h a b c - kk W x h a b)
    + ff W x h τ a c * (sig W x h a b c - kk W x h a c)
    + ff W x h τ b c * (sig W x h a b c - kk W x h b c)

/-- `λ = E* f(a, b)`. -/
@[expose] noncomputable def lam : ℝ := palm W x (fun a b _ => ff W x h τ a b)

/-- `Q₂ = (1/3) E* ∑_{i<j} fᵢ fⱼ`. -/
@[expose] noncomputable def Q2 : ℝ :=
  palm W x (fun a b c => ff W x h τ a b * ff W x h τ a c + ff W x h τ a b * ff W x h τ b c
    + ff W x h τ a c * ff W x h τ b c) / 3

/-- `u_t = t (1 - t²/2)`. -/
@[expose] noncomputable def ut (t : ℝ) : ℝ := t * (1 - t ^ 2 / 2)

/-- `v_t = ∑_{j=1}^4 (-τ)^{j-1} u_t^j / j!` for `t ≤ t_η`, and `0` otherwise. -/
@[expose] noncomputable def vt (tη t : ℝ) : ℝ :=
  if t ≤ tη then
    ut t - τ * ut t ^ 2 / 2 + τ ^ 2 * ut t ^ 3 / 6 - τ ^ 3 * ut t ^ 4 / 24
  else 0

/-- `Θ_t = (1/3) E*[(1 + 2t²) δ + v_t (∑ fᵢ² - τ δ)]`. -/
@[expose] noncomputable def Theta (tη t : ℝ) : ℝ :=
  palm W x (fun a b c => (1 + 2 * t ^ 2) * delta W x h τ a b c
    + vt τ tη t * (sumsq W x h τ a b c - τ * delta W x h τ a b c)) / 3

/-- The paper's cap `τ = 0.75104`. -/
@[expose] noncomputable def tau0 : ℝ := 0.75104

/-- The paper's threshold `t_η = 0.61646`. -/
@[expose] noncomputable def tEta0 : ℝ := 0.61646

variable {W x h τ}

/-! ### Symmetry -/

omit [Fintype X] in
theorem tri_swap12 (a b c : X) : tri a b c = tri b a c := by
  unfold tri; abel

omit [Fintype X] in
theorem tri_swap23 (a b c : X) : tri a b c = tri a c b := by
  unfold tri; abel

omit [Fintype X] in
theorem Wt_swap12 (a b c : X) : Wt W a b c = Wt W b a c := by
  unfold Wt; rw [tri_swap12]

omit [Fintype X] in
theorem Wt_swap23 (a b c : X) : Wt W a b c = Wt W a c b := by
  unfold Wt; rw [tri_swap23]

omit [Fintype X] in
theorem Wt_swap13 (a b c : X) : Wt W a b c = Wt W c b a := by
  rw [Wt_swap12, Wt_swap23, Wt_swap12]

omit [Fintype X] in
theorem Wt_nonneg (a b c : X) : 0 ≤ Wt W a b c := Wi_nonneg _

omit [Fintype X] in
theorem Wt_le_one (a b c : X) : Wt W a b c ≤ 1 := Wi_le_one _

theorem K_symm (a b : X) : K W x a b = K W x b a := by
  unfold K; simp_rw [Wt_swap12 a b]

theorem kk_symm (a b : X) : kk W x h a b = kk W x h b a := by
  unfold kk; rw [K_symm]

theorem ff_symm (a b : X) : ff W x h τ a b = ff W x h τ b a := by
  unfold ff; rw [kk_symm]

theorem dpair_symm (a b : X) : dpair W x h τ a b = dpair W x h τ b a := by
  unfold dpair; rw [ff_symm, kk_symm]

section nonneg

variable (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) (hτ : 0 ≤ τ)
include hx

theorem K_nonneg (a b : X) : 0 ≤ K W x a b :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hx c) (Wt_nonneg a b c)

include hh in
theorem kk_nonneg (a b : X) : 0 ≤ kk W x h a b := div_nonneg (K_nonneg hx a b) hh.le

include hh hτ in
theorem ff_nonneg (a b : X) : 0 ≤ ff W x h τ a b := le_min (kk_nonneg hx hh a b) hτ

omit hx in
theorem ff_le_tau (a b : X) : ff W x h τ a b ≤ τ := min_le_right _ _

omit hx in
theorem ff_le_kk (a b : X) : ff W x h τ a b ≤ kk W x h a b := min_le_left _ _

end nonneg

/-! ### The Palm law -/

theorem palm_swap12 (g : X → X → X → ℝ) : palm W x g = palm W x (fun a b c => g b a c) := by
  unfold palm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Wt_swap12]; ring

theorem palm_swap23 (g : X → X → X → ℝ) : palm W x g = palm W x (fun a b c => g a c b) := by
  unfold palm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Wt_swap23]; ring

theorem palm_swap13 (g : X → X → X → ℝ) : palm W x g = palm W x (fun a b c => g c b a) := by
  rw [palm_swap12, palm_swap23, palm_swap12]

theorem palm_add (g₁ g₂ : X → X → X → ℝ) :
    palm W x (fun a b c => g₁ a b c + g₂ a b c) = palm W x g₁ + palm W x g₂ := by
  unfold palm
  rw [← add_div]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib]

theorem palm_smul (r : ℝ) (g : X → X → X → ℝ) :
    palm W x (fun a b c => r * g a b c) = r * palm W x g := by
  unfold palm
  rw [mul_div_assoc']
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem palm_congr {g₁ g₂ : X → X → X → ℝ} (hg : ∀ a b c, g₁ a b c = g₂ a b c) :
    palm W x g₁ = palm W x g₂ := by
  unfold palm; simp_rw [hg]

/-- A function of one pair has the same Palm mean on each of the three pairs, so
`E* g(a,b) = (1/3) E* (g(a,b) + g(a,c) + g(b,c))`. -/
theorem palm_pair_three (g : X → X → ℝ) (hg : ∀ a b, g a b = g b a) :
    palm W x (fun a b _ => g a b)
      = palm W x (fun a b c => g a b + g a c + g b c) / 3 := by
  have h1 : palm W x (fun a _ c => g a c) = palm W x (fun a b _ => g a b) := by
    rw [palm_swap23]
  have h2 : palm W x (fun _ b c => g b c) = palm W x (fun a b _ => g a b) := by
    rw [palm_swap13]; simp_rw [hg]
  rw [palm_add, palm_add, h1, h2]
  ring

/-- `p = ∑ x_a x_b x_c W(a, b, c)` for `ℓ = 2`. -/
theorem pmass_two : pmass 2 W x = ∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c := by
  rw [pmass_eq_tint, tint_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tint_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tint_one, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : unit c + unit b + unit a = tri a b c := by unfold tri; abel
  rw [this, Wt]
  ring

/-- Regularity for `ℓ = 2`: `∫ K(a, b) db = p`. -/
theorem regular_two (hreg : Regular 2 W x) (a : X) : ∑ b, x b * K W x a b = pmass 2 W x := by
  have := regular_tint hreg a
  rw [tint_succ] at this
  rw [← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tint_one, K, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : unit c + unit b + unit a = tri a b c := by unfold tri; abel
  rw [this, Wt]

theorem regular_two' (hreg : Regular 2 W x) (b : X) : ∑ a, x a * K W x a b = pmass 2 W x := by
  simp_rw [K_symm _ b]; exact regular_two hreg b

/-- `∫∫ K = p`. -/
theorem sum_K (hreg : Regular 2 W x) (hsum : ∑ i, x i = 1) :
    ∑ a, ∑ b, x a * x b * K W x a b = pmass 2 W x := by
  have : ∀ a, ∑ b, x a * x b * K W x a b = x a * pmass 2 W x := by
    intro a
    rw [← regular_two hreg a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [this, ← Finset.sum_mul, hsum, one_mul]

/-- `E* g(a, b) = p⁻¹ ∫∫ K(a, b) g(a, b)`. -/
theorem palm_pair (g : X → X → ℝ) :
    palm W x (fun a b _ => g a b) = (∑ a, ∑ b, x a * x b * K W x a b * g a b) / pmass 2 W x := by
  unfold palm K
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- `∫∫ g = h E*[g / k]` whenever `g` vanishes where `k = 0` (and `h² = p`). -/
theorem sum_pair_eq_palm (hh : 0 < h) (hp : h ^ 2 = pmass 2 W x) (g : X → X → ℝ)
    (hg : ∀ a b, kk W x h a b = 0 → g a b = 0) :
    ∑ a, ∑ b, x a * x b * g a b = h * palm W x (fun a b _ => g a b / kk W x h a b) := by
  rw [palm_pair, ← hp]
  rw [mul_div_assoc', eq_div_iff (by positivity), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hk : kk W x h a b = 0
  · rw [hg a b hk]; simp
  · have hK : K W x a b = h * kk W x h a b := by unfold kk; field_simp
    rw [hK]
    field_simp

/-- `∫∫∫ W(a,b,c) g(a,b,c) = p E* g`. -/
theorem sum_triple_eq_palm (hp : 0 < pmass 2 W x) (g : X → X → X → ℝ) :
    ∑ a, ∑ b, ∑ c, x a * x b * x c * Wt W a b c * g a b c = pmass 2 W x * palm W x g := by
  unfold palm
  field_simp

/-! ### Pointwise identities -/

/-- `f³/k = f² - τ (f - f²/k)` for `f = min(k, τ)`, `k ≥ 0`. -/
theorem ff_cube_div (hτ : 0 < τ) {a b : X} (hk : 0 ≤ kk W x h a b) :
    ff W x h τ a b ^ 3 / kk W x h a b
      = ff W x h τ a b ^ 2 - τ * dpair W x h τ a b := by
  unfold dpair ff
  rcases le_total (kk W x h a b) τ with hkt | hkt
  · rw [min_eq_left hkt]
    rcases eq_or_lt_of_le hk with h0 | hpos
    · rw [← h0]; simp
    · field_simp; ring
  · rw [min_eq_right hkt]
    have : 0 < kk W x h a b := lt_of_lt_of_le hτ hkt
    field_simp; ring

/-- `Q₂ = E*[Y²/9 - V_f/6]` with `V_f = ∑ fᵢ² - Y²/3`. -/
theorem Q2_eq :
    Q2 W x h τ = palm W x (fun a b c => Ysum W x h τ a b c ^ 2 / 9
      - (sumsq W x h τ a b c - Ysum W x h τ a b c ^ 2 / 3) / 6) := by
  unfold Q2
  rw [div_eq_iff (by norm_num : (3 : ℝ) ≠ 0), mul_comm, ← palm_smul]
  refine palm_congr fun a b c => ?_
  unfold Ysum sumsq
  ring

/-- `λ = E* Y / 3`. -/
theorem lam_eq : lam W x h τ = palm W x (Ysum W x h τ) / 3 := by
  unfold lam
  rw [palm_pair_three _ ff_symm]
  rfl

end

end S6

end Papers.turan_poisson_insertion
