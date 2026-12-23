/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Triple

/-!
# Section 5.3: the densities `ψ`, the mass `M` and the bounds on `Ξ` (Lemma 5.3)

For a cutoff `d ≥ 0`, `W^{≤d}(r,a,b)` (`Wle`) is `W(r,a,b)` with all three normalized pair
codegrees at most `d`; `λ_d = E*[k(a,b) W^{≤d}]` (`lam`), `β` is the Palm probability that the
largest normalized pair codegree exceeds `d` (`betaP`). The densities are
`ψ_r(a,b) = W^{≤d}(r,a,b)/p` (`psi`), `ψ̄_r(a) = ∫ ψ_r(a,b) db` (`psib`) and
`|ψ_r| = ∫ ψ̄_r` (`psin`). The measure `ν = ψ_r(a,b) ψ_r(c,e) dr da db dc de` is written as the
finite sum `nuI d f`; `ν'` is `ν` restricted to `NoTri a b c e` and multiplied by `1/N_pm`
(`wM`), and `M = ν'(1)` (`Mmass`).

Main results:
* `psin_nonneg`, `psin_le_one`, `sum_psin`, `psib_le`: `0 ≤ |ψ_r| ≤ 1`, `∫|ψ_r| = 1 - β`,
  `ψ̄_r(a) ≤ K(r,a) 1{k(r,a) ≤ d}/p ≤ d/h`;
* `psi2_le` (5.3) and `first_moment` (5.4);
* `nu_one_ge`: `ν(1) ≥ (1 - β)²`;
* `lemma_5_3`: `M ≥ (1 - β)² - 5 d λ_d`;
* `Xi_le`: `∫ Ξ dν' ≤ ∫ Ξ dν ≤ 10 λ_d`, `∫ Ξ_o dν' ≤ 6 λ_d`, `∫ Ξ_v dν' ≤ 4 λ_d`.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

section defs

variable (W : (X → ℕ) → Prop) (x : X → ℝ) (h d : ℝ)

/-- `W^{≤d}(r,a,b)`: a forbidden triple whose three normalized pair codegrees are `≤ d`. -/
@[expose] def Wle (r a b : X) : Prop :=
  W (unit r + unit a + unit b) ∧ kn W x h r a ≤ d ∧ kn W x h r b ≤ d ∧ kn W x h a b ≤ d

/-- `ψ_r(a,b) = W^{≤d}(r,a,b)/p`. -/
@[expose] noncomputable def psi (r a b : X) : ℝ := indR (Wle W x h d r a b) / pmass 2 W x

/-- `ψ̄_r(a) = ∫ ψ_r(a,b) db`. -/
@[expose] noncomputable def psib (r a : X) : ℝ := ∑ b, x b * psi W x h d r a b

/-- `|ψ_r| = ∫ ψ̄_r(a) da`. -/
@[expose] noncomputable def psin (r : X) : ℝ := ∑ a, x a * psib W x h d r a

/-- `λ_d = E*[k(a,b) W^{≤d}]`. -/
@[expose] noncomputable def lam : ℝ :=
  Estar W x (fun r a b => kn W x h a b * indR (Wle W x h d r a b))

/-- The largest normalized pair codegree `m` of a triple. -/
@[expose] noncomputable def kmax (a b c : X) : ℝ :=
  max (max (kn W x h a b) (kn W x h a c)) (kn W x h b c)

/-- `β`: the Palm probability that `m > d`. -/
@[expose] noncomputable def betaP : ℝ := Estar W x (fun a b c => indR (d < kmax W x h a b c))

/-- Integration against `ν = ψ_r(a,b) ψ_r(c,e) dr da db dc de`. -/
@[expose] noncomputable def nuI (f : X → X → X → X → X → ℝ) : ℝ :=
  ∑ r, ∑ a, ∑ b, ∑ c, ∑ e, x r * x a * x b * x c * x e *
    (psi W x h d r a b * psi W x h d r c e) * f r a b c e

/-- `N_pm`: the number of perfect matchings of the `W^{≤d}`-link of `r` on `a, b, c, e`. -/
@[expose] noncomputable def Npm (r a b c e : X) : ℝ :=
  indR (Wle W x h d r a b) * indR (Wle W x h d r c e)
    + indR (Wle W x h d r a c) * indR (Wle W x h d r b e)
    + indR (Wle W x h d r a e) * indR (Wle W x h d r b c)

/-- The four labels `a, b, c, e` carry no forbidden triple. -/
@[expose] def NoTri (a b c e : X) : Prop :=
  ¬ W (unit a + unit b + unit c) ∧ ¬ W (unit a + unit b + unit e) ∧
    ¬ W (unit a + unit c + unit e) ∧ ¬ W (unit b + unit c + unit e)

/-- The density of `ν'` with respect to `ν`: `1_{NoTri} / N_pm`. -/
@[expose] noncomputable def wM (r a b c e : X) : ℝ := indR (NoTri W a b c e) / Npm W x h d r a b c e

/-- `M = ν'(1)`. -/
@[expose] noncomputable def Mmass : ℝ := nuI W x h d (fun r a b c e => wM W x h d r a b c e)

/-- `Ξ_o`: the sum of `k` over the six pairs among `a, b, c, e`. -/
@[expose] noncomputable def Xio (a b c e : X) : ℝ :=
  kn W x h a b + kn W x h a c + kn W x h a e + kn W x h b c + kn W x h b e + kn W x h c e

/-- `Ξ_v`: the sum of `k` over the four pairs containing the root. -/
@[expose] noncomputable def Xiv (r a b c e : X) : ℝ :=
  kn W x h r a + kn W x h r b + kn W x h r c + kn W x h r e

end defs

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h d : ℝ}

/-! ### Symmetries -/

theorem kn_comm (a b : X) : kn W x h a b = kn W x h b a := by unfold kn; rw [Kp_comm]

theorem Wle_swap12 (r a b : X) : Wle W x h d r a b ↔ Wle W x h d a r b := by
  unfold Wle
  rw [(unit3_comm r a b).1, kn_comm r a]
  tauto

theorem Wle_swap23 (r a b : X) : Wle W x h d r a b ↔ Wle W x h d r b a := by
  unfold Wle
  rw [(unit3_comm r a b).2, kn_comm a b]
  tauto

theorem psi_swap23 (r a b : X) : psi W x h d r a b = psi W x h d r b a := by
  unfold psi; rw [propext (Wle_swap23 r a b)]

theorem psi_swap12 (r a b : X) : psi W x h d r a b = psi W x h d a r b := by
  unfold psi; rw [propext (Wle_swap12 r a b)]

theorem Wle_W {r a b : X} (hw : Wle W x h d r a b) : W (unit r + unit a + unit b) := hw.1

theorem indR_Wle_le (r a b : X) : indR (Wle W x h d r a b) ≤ Wi3 W r a b := by
  by_cases hw : Wle W x h d r a b
  · rw [indR_of hw]; simp [Wi3, Wi, hw.1]
  · rw [indR_of_not hw]; exact Wi3_nonneg _ _ _

theorem Wi3_mul_indR_Wle (r a b : X) :
    Wi3 W r a b * indR (Wle W x h d r a b) = indR (Wle W x h d r a b) := by
  by_cases hw : Wle W x h d r a b
  · rw [indR_of hw]; simp [Wi3, Wi, hw.1]
  · rw [indR_of_not hw, mul_zero]

omit [DecidableEq X] in
/-- Relabelling `(r,a,b) ↦ (b,a,r)` in a triple sum. -/
theorem sum3_swap13 (F : X → X → X → ℝ) :
    ∑ r, ∑ a, ∑ b, F r a b = ∑ r, ∑ a, ∑ b, F b a r := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

omit [DecidableEq X] in
/-- Exchanging `(a,b)` and `(c,e)` in a four-fold sum. -/
theorem sum4_swap (F : X → X → X → X → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ a, ∑ b, ∑ c, ∑ e, F c e a b := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ a, ∑ c, ∑ b, ∑ e, F a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, F a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, F a b c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem nuI_swap_ce (f : X → X → X → X → X → ℝ) :
    nuI W x h d f = nuI W x h d (fun r a b c e => f r a b e c) := by
  unfold nuI
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
  rw [psi_swap23 r c e]; ring

theorem nuI_swap_ab (f : X → X → X → X → X → ℝ) :
    nuI W x h d f = nuI W x h d (fun r a b c e => f r b a c e) := by
  unfold nuI
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  rw [psi_swap23 r b a]; ring

theorem nuI_swap_pairs (f : X → X → X → X → X → ℝ) :
    nuI W x h d f = nuI W x h d (fun r a b c e => f r c e a b) := by
  unfold nuI
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-! ### Linearity and monotonicity of `ν` -/

theorem nuI_add (f g : X → X → X → X → X → ℝ) :
    nuI W x h d (fun r a b c e => f r a b c e + g r a b c e) = nuI W x h d f + nuI W x h d g := by
  unfold nuI
  simp only [mul_add, Finset.sum_add_distrib]

theorem nuI_smul (k : ℝ) (f : X → X → X → X → X → ℝ) :
    nuI W x h d (fun r a b c e => k * f r a b c e) = k * nuI W x h d f := by
  unfold nuI
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => ?_
  ring

theorem psi_nonneg (hp : 0 < pmass 2 W x) (r a b : X) : 0 ≤ psi W x h d r a b :=
  div_nonneg (indR_nonneg _) hp.le

theorem nuI_weight_nonneg (hx0 : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) (r a b c e : X) :
    0 ≤ x r * x a * x b * x c * x e * (psi W x h d r a b * psi W x h d r c e) := by
  have := psi_nonneg (h := h) (d := d) hp r a b
  have := psi_nonneg (h := h) (d := d) hp r c e
  have := hx0 r; have := hx0 a; have := hx0 b; have := hx0 c; have := hx0 e
  positivity

/-- `ν` is monotone, where it only matters on the support of `ν`. -/
theorem nuI_mono (hx0 : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) {f g : X → X → X → X → X → ℝ}
    (hfg : ∀ r a b c e, Wle W x h d r a b → Wle W x h d r c e → f r a b c e ≤ g r a b c e) :
    nuI W x h d f ≤ nuI W x h d g := by
  unfold nuI
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => ?_
  by_cases h1 : Wle W x h d r a b
  · by_cases h2 : Wle W x h d r c e
    · exact mul_le_mul_of_nonneg_left (hfg r a b c e h1 h2) (nuI_weight_nonneg hx0 hp r a b c e)
    · have : psi W x h d r c e = 0 := by simp [psi, indR_of_not h2]
      simp [this]
  · have : psi W x h d r a b = 0 := by simp [psi, indR_of_not h1]
    simp [this]

/-! ### Collapsing integrals -/

/-- For `f` not depending on `e`, integrating out `e` gives the factor `ψ̄_r(c)`. -/
theorem nuI_noE (g : X → X → X → X → ℝ) :
    nuI W x h d (fun r a b c _ => g r a b c)
      = ∑ r, ∑ a, ∑ b, ∑ c, x r * x a * x b * x c *
          (psi W x h d r a b * psib W x h d r c) * g r a b c := by
  unfold nuI
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [psib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- For `f` depending only on `r, a, c`, both prescribed pairs collapse. -/
theorem nuI_rac (g : X → X → X → ℝ) :
    nuI W x h d (fun r a _ c _ => g r a c)
      = ∑ r, ∑ a, ∑ c, x r * x a * x c * (psib W x h d r a * psib W x h d r c) * g r a c := by
  rw [nuI_noE]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : psib W x h d r a = ∑ b, x b * psi W x h d r a b := rfl
  rw [e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- For `f` depending only on `r, a, b`, integrating out the second pair gives `|ψ_r|`. -/
theorem nuI_rab (g : X → X → X → ℝ) :
    nuI W x h d (fun r a b _ _ => g r a b)
      = ∑ r, ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * psin W x h d r * g r a b := by
  rw [nuI_noE]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  simp only [psin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### The basic facts on `ψ` -/

section facts

variable (hx0 : ∀ i, 0 ≤ x i) (hreg : Regular 2 W x) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x)

include hhp hh in
theorem pmass_pos' : 0 < pmass 2 W x := by rw [← hhp]; positivity

theorem lam_eq (hp : 0 < pmass 2 W x) :
    lam W x h d = ∑ r, ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * kn W x h a b := by
  unfold lam Estar psi
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := Wi3_mul_indR_Wle (W := W) (x := x) (h := h) (d := d) r a b
  field_simp
  linear_combination (x r * x a * x b * kn W x h a b) * this

/-- The same first moment with the pair `(r,a)`. -/
theorem lam_eq_ra (hp : 0 < pmass 2 W x) :
    lam W x h d = ∑ r, ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * kn W x h r a := by
  rw [lam_eq hp, sum3_swap13]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [psi_swap12 b a r, psi_swap23 a b r, psi_swap12 a r b, kn_comm a r]; ring

include hx0 hhp hh in
theorem psin_nonneg (r : X) : 0 ≤ psin W x h d r :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hx0 a) (Finset.sum_nonneg fun b _ =>
    mul_nonneg (hx0 b) (psi_nonneg (pmass_pos' hh hhp) r a b))

include hx0 hreg hhp hh in
theorem psin_le_one (r : X) : psin W x h d r ≤ 1 := by
  have hp := pmass_pos' hh hhp
  unfold psin psib psi
  calc ∑ a, x a * ∑ b, x b * (indR (Wle W x h d r a b) / pmass 2 W x)
      ≤ ∑ a, x a * ∑ b, x b * (Wi3 W r a b / pmass 2 W x) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (indR_Wle_le r a b) hp.le) (hx0 b)) (hx0 a)
    _ = (∑ a, ∑ b, x a * x b * Wi3 W r a b) / pmass 2 W x := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = 1 := by rw [regular3 hreg r, div_self hp.ne']

theorem kmax_le_iff (a b c : X) :
    kmax W x h a b c ≤ d ↔ kn W x h a b ≤ d ∧ kn W x h a c ≤ d ∧ kn W x h b c ≤ d := by
  unfold kmax; simp only [max_le_iff]; tauto

include hhp hh in
/-- `∫ |ψ_r| dr = 1 - β`. -/
theorem sum_psin : ∑ r, x r * psin W x h d r = 1 - betaP W x h d := by
  have hp := pmass_pos' hh hhp
  have key : ∀ r a b, Wi3 W r a b * (1 - indR (d < kmax W x h r a b))
      = indR (Wle W x h d r a b) := by
    intro r a b
    by_cases hW : W (unit r + unit a + unit b)
    · have h1 : Wi3 W r a b = 1 := by simp [Wi3, Wi, hW]
      rw [h1, one_mul]
      by_cases hk : d < kmax W x h r a b
      · have hn : ¬ Wle W x h d r a b := fun hw => by
          have := (kmax_le_iff (W := W) (x := x) (h := h) (d := d) r a b).2
            ⟨hw.2.1, hw.2.2.1, hw.2.2.2⟩
          linarith
        rw [indR_of hk, indR_of_not hn]; ring
      · have hle := (kmax_le_iff (W := W) (x := x) (h := h) (d := d) r a b).1 (not_lt.1 hk)
        rw [indR_of_not hk, indR_of ⟨hW, hle⟩]; ring
    · have h0 : Wi3 W r a b = 0 := by simp [Wi3, Wi, hW]
      rw [h0, zero_mul, indR_of_not (fun hw => hW hw.1)]
  have h1 : (∑ r, x r * psin W x h d r) * pmass 2 W x
      = ∑ r, ∑ a, ∑ b, x r * x a * x b * indR (Wle W x h d r a b) := by
    unfold psin psib psi
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  have hb : betaP W x h d * pmass 2 W x
      = ∑ r, ∑ a, ∑ b, x r * x a * x b * Wi3 W r a b * indR (d < kmax W x h r a b) := by
    unfold betaP Estar; field_simp
  have h2 : (1 - betaP W x h d) * pmass 2 W x
      = ∑ r, ∑ a, ∑ b, x r * x a * x b * indR (Wle W x h d r a b) := by
    rw [sub_mul, one_mul, hb]
    conv_lhs => rw [pmass_eq_sum3]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← key]; ring
  exact mul_right_cancel₀ hp.ne' (h1.trans h2.symm)

theorem indR_Wle_le_ra (r a b : X) :
    indR (Wle W x h d r a b) ≤ Wi3 W r a b * indR (kn W x h r a ≤ d) := by
  by_cases hw : Wle W x h d r a b
  · rw [indR_of hw, indR_of hw.2.1]; simp [Wi3, Wi, hw.1]
  · rw [indR_of_not hw]; exact mul_nonneg (Wi3_nonneg _ _ _) (indR_nonneg _)

include hx0 hhp hh in
/-- `ψ̄_r(a) ≤ K(r,a) 1{k(r,a) ≤ d}/p ≤ d/h`. -/
theorem psib_le (hd : 0 ≤ d) (r a : X) :
    psib W x h d r a ≤ Kp W x r a * indR (kn W x h r a ≤ d) / pmass 2 W x ∧
      Kp W x r a * indR (kn W x h r a ≤ d) / pmass 2 W x ≤ d / h := by
  have hp := pmass_pos' hh hhp
  constructor
  · unfold psib psi Kp
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Wi3_swap23 r a b] at *
    have := indR_Wle_le_ra (W := W) (x := x) (h := h) (d := d) r a b
    rw [Wi3_swap23] at this
    rw [mul_div_assoc', mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (hx0 b)) hp.le
  · by_cases hk : kn W x h r a ≤ d
    · rw [indR_of hk, mul_one, ← hhp, div_le_div_iff₀ (by positivity) hh]
      unfold kn at hk
      rw [div_le_iff₀ hh] at hk
      nlinarith
    · rw [indR_of_not hk, mul_zero, zero_div]; exact div_nonneg hd hh.le

include hx0 hhp hh in
theorem psib_nonneg (r a : X) : 0 ≤ psib W x h d r a :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hx0 b) (psi_nonneg (pmass_pos' hh hhp) r a b)

include hx0 hhp hh in
theorem psib_le_K (r a : X) : psib W x h d r a ≤ Kp W x r a / pmass 2 W x := by
  have hp := pmass_pos' hh hhp
  unfold psib psi Kp
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hp.le) (hx0 b)
  exact indR_Wle_le r a b

include hhp hh in
/-- **(5.4)**: `∫ ψ_r(a,b) K(a,b) = h λ_d`. -/
theorem first_moment :
    ∑ r, ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * Kp W x a b = h * lam W x h d := by
  rw [lam_eq (pmass_pos' hh hhp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold kn; field_simp

include hhp hh in
/-- (5.4) for the pair `(r,a)`. -/
theorem first_moment_ra :
    ∑ r, ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * Kp W x r a = h * lam W x h d := by
  rw [lam_eq_ra (pmass_pos' hh hhp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold kn; field_simp

theorem sum_psib_K :
    ∑ r, ∑ a, x r * x a * psib W x h d r a * Kp W x r a
      = ∑ r, ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * Kp W x r a := by
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
  unfold psib
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

include hx0 hhp hh in
/-- **(5.3)**: `∫∫ ψ̄_r(a)² ≤ λ_d / h`. -/
theorem psi2_le : ∑ r, ∑ a, x r * x a * psib W x h d r a ^ 2 ≤ lam W x h d / h := by
  have hp := pmass_pos' hh hhp
  calc ∑ r, ∑ a, x r * x a * psib W x h d r a ^ 2
      ≤ ∑ r, ∑ a, x r * x a * psib W x h d r a * Kp W x r a / pmass 2 W x := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => ?_
        have h1 := psib_le_K hx0 hh hhp (d := d) r a
        have h0 := psib_nonneg hx0 hh hhp (d := d) r a
        rw [mul_div_assoc, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (hx0 r) (hx0 a)) h0)
    _ = (∑ r, ∑ a, x r * x a * psib W x h d r a * Kp W x r a) / pmass 2 W x := by
        rw [Finset.sum_div]; simp_rw [Finset.sum_div]
    _ = lam W x h d / h := by
        rw [sum_psib_K, first_moment_ra hh hhp, ← hhp]; field_simp

include hx0 hhp hh in
theorem sum_psib_K_le (hd : 0 ≤ d) {g : X → X → X → ℝ} (hg0 : ∀ r a c, 0 ≤ g r a c)
    (hgW : ∀ r a c, g r a c ≤ Wi3 W r a c) :
    ∑ r, ∑ a, ∑ c, x r * x a * x c * (psib W x h d r a * psib W x h d r c) * g r a c
      ≤ d * lam W x h d := by
  have hp := pmass_pos' hh hhp
  calc _ ≤ ∑ r, ∑ a, ∑ c, x r * x a * x c * (psib W x h d r a * (d / h)) * Wi3 W r a c := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun c _ => ?_
        have h1 := psib_le hx0 hh hhp hd r c
        have hb := psib_nonneg hx0 hh hhp (d := d) r a
        have hc := psib_nonneg hx0 hh hhp (d := d) r c
        have hxx := mul_nonneg (mul_nonneg (hx0 r) (hx0 a)) (hx0 c)
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h1.1.trans h1.2) hb) hxx) (hgW r a c) (hg0 r a c)
          (mul_nonneg hxx (mul_nonneg hb (div_nonneg hd hh.le)))
    _ = d / h * ∑ r, ∑ a, x r * x a * psib W x h d r a * Kp W x r a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold Kp
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = d * lam W x h d := by
        rw [sum_psib_K, first_moment_ra hh hhp]; field_simp

end facts

/-! ### `ν(1)`, Lemma 5.3 and the bounds on `Ξ` -/

section lemma53

variable (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) (hh : 0 < h)
  (hhp : h ^ 2 = pmass 2 W x)

theorem psin_eq (r : X) :
    psin W x h d r = ∑ a, ∑ b, x a * x b * psi W x h d r a b := by
  simp only [psin, psib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem nu_one_eq : nuI W x h d (fun _ _ _ _ _ => 1) = ∑ r, x r * psin W x h d r ^ 2 := by
  rw [nuI_rab (g := fun _ _ _ => (1 : ℝ))]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * psin W x h d r * 1
      = x r * psin W x h d r * ∑ a, ∑ b, x a * x b * psi W x h d r a b := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = x r * psin W x h d r ^ 2 := by rw [← psin_eq]; ring

include hx0 hsum hhp hh in
/-- `ν(1) = ∫ |ψ_r|² dr ≥ (1 - β)²`. -/
theorem nu_one_ge : (1 - betaP W x h d) ^ 2 ≤ nuI W x h d (fun _ _ _ _ _ => 1) := by
  rw [nu_one_eq, ← sum_psin hh hhp]
  set m := ∑ r, x r * psin W x h d r
  have h0 : 0 ≤ ∑ r, x r * (psin W x h d r - m) ^ 2 :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hx0 r) (sq_nonneg _)
  have e : ∑ r, x r * (psin W x h d r - m) ^ 2
      = ∑ r, x r * psin W x h d r ^ 2 - 2 * m * m + m ^ 2 * ∑ r, x r := by
    have : ∀ r, x r * (psin W x h d r - m) ^ 2
        = x r * psin W x h d r ^ 2 - 2 * m * (x r * psin W x h d r) + m ^ 2 * x r :=
      fun r => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, m]
  rw [e, hsum] at h0
  nlinarith

theorem Npm_eq {r a b c e : X} (h1 : Wle W x h d r a b) (h2 : Wle W x h d r c e) :
    Npm W x h d r a b c e = 1 + indR (Wle W x h d r a c ∧ Wle W x h d r b e)
      + indR (Wle W x h d r a e ∧ Wle W x h d r b c) := by
  unfold Npm; rw [indR_of h1, indR_of h2, indR_and, indR_and]; ring

theorem Npm_ge_one {r a b c e : X} (h1 : Wle W x h d r a b) (h2 : Wle W x h d r c e) :
    1 ≤ Npm W x h d r a b c e := by
  rw [Npm_eq h1 h2]; linarith [indR_nonneg (Wle W x h d r a c ∧ Wle W x h d r b e),
    indR_nonneg (Wle W x h d r a e ∧ Wle W x h d r b c)]

theorem wM_nonneg {r a b c e : X} (h1 : Wle W x h d r a b) (h2 : Wle W x h d r c e) :
    0 ≤ wM W x h d r a b c e :=
  div_nonneg (indR_nonneg _) (zero_le_one.trans (Npm_ge_one h1 h2))

theorem wM_le_one {r a b c e : X} (h1 : Wle W x h d r a b) (h2 : Wle W x h d r c e) :
    wM W x h d r a b c e ≤ 1 := by
  unfold wM
  rw [div_le_one (zero_lt_one.trans_le (Npm_ge_one h1 h2))]
  exact (indR_le_one _).trans (Npm_ge_one h1 h2)

/-- The pointwise inequality behind Lemma 5.3. -/
theorem one_sub_wM_le {r a b c e : X} (h1 : Wle W x h d r a b) (h2 : Wle W x h d r c e) :
    1 - wM W x h d r a b c e
      ≤ Wi3 W a b c + Wi3 W a b e + Wi3 W a c e + Wi3 W b c e
        + (1 / 2 * indR (Wle W x h d r a c) + 1 / 2 * indR (Wle W x h d r a e)) := by
  have hW := fun a b c : X => Wi3_nonneg (W := W) a b c
  have hi := fun A : Prop => indR_nonneg A
  by_cases hT : NoTri W a b c e
  · unfold wM
    rw [indR_of hT, Npm_eq h1 h2]
    by_cases hA : Wle W x h d r a c ∧ Wle W x h d r b e <;>
      by_cases hB : Wle W x h d r a e ∧ Wle W x h d r b c
    · rw [indR_of hA, indR_of hB, indR_of hA.1, indR_of hB.1]
      linarith [hW a b c, hW a b e, hW a c e, hW b c e]
    · rw [indR_of hA, indR_of_not hB, indR_of hA.1]
      linarith [hW a b c, hW a b e, hW a c e, hW b c e, hi (Wle W x h d r a e)]
    · rw [indR_of_not hA, indR_of hB, indR_of hB.1]
      linarith [hW a b c, hW a b e, hW a c e, hW b c e, hi (Wle W x h d r a c)]
    · rw [indR_of_not hA, indR_of_not hB]
      linarith [hW a b c, hW a b e, hW a c e, hW b c e, hi (Wle W x h d r a c),
        hi (Wle W x h d r a e)]
  · unfold wM
    rw [indR_of_not hT, zero_div, sub_zero]
    have hor : W (unit a + unit b + unit c) ∨ W (unit a + unit b + unit e) ∨
        W (unit a + unit c + unit e) ∨ W (unit b + unit c + unit e) := by
      unfold NoTri at hT; tauto
    have hone : ∀ {p q s : X}, W (unit p + unit q + unit s) → Wi3 W p q s = 1 := fun hw => by
      simp [Wi3, Wi, hw]
    rcases hor with hw | hw | hw | hw <;> rw [hone hw] <;>
      linarith [hW a b c, hW a b e, hW a c e, hW b c e, hi (Wle W x h d r a c),
        hi (Wle W x h d r a e)]

include hx0 hh hhp in
theorem nuI_triple_le (hd : 0 ≤ d) :
    nuI W x h d (fun _ a b c _ => Wi3 W a b c) ≤ d * lam W x h d := by
  have hp := pmass_pos' hh hhp
  rw [nuI_noE (g := fun _ a b c => Wi3 W a b c)]
  calc _ ≤ ∑ r, ∑ a, ∑ b, ∑ c, x r * x a * x b * x c *
        (psi W x h d r a b * (d / h)) * Wi3 W a b c := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
        have h1 := psib_le hx0 hh hhp hd r c
        have hxx := mul_nonneg (mul_nonneg (mul_nonneg (hx0 r) (hx0 a)) (hx0 b)) (hx0 c)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h1.1.trans h1.2) (psi_nonneg hp r a b)) hxx)
          (Wi3_nonneg a b c)
    _ = d / h * ∑ r, ∑ a, ∑ b, x r * x a * x b * psi W x h d r a b * Kp W x a b := by
        simp only [Kp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = d * lam W x h d := by rw [first_moment hh hhp]; field_simp

include hx0 hh hhp in
/-- **Lemma 5.3**: `M ≥ (1 - β)² - 5 d λ_d`. -/
theorem lemma_5_3 (hsum : ∑ i, x i = 1) (hd : 0 ≤ d) :
    (1 - betaP W x h d) ^ 2 - 5 * d * lam W x h d ≤ Mmass W x h d := by
  have hp := pmass_pos' hh hhp
  have h1 := nu_one_ge hx0 hsum hh hhp (d := d)
  -- `ν(1) - M ≤ ν(…)`
  have hmono := nuI_mono (W := W) (x := x) (h := h) (d := d) hx0 hp
    (f := fun r a b c e => 1 - wM W x h d r a b c e)
    (g := fun r a b c e => Wi3 W a b c + Wi3 W a b e + Wi3 W a c e + Wi3 W b c e
        + (1 / 2 * indR (Wle W x h d r a c) + 1 / 2 * indR (Wle W x h d r a e)))
    fun r a b c e h1 h2 => one_sub_wM_le h1 h2
  have eL : nuI W x h d (fun r a b c e => 1 - wM W x h d r a b c e)
      = nuI W x h d (fun _ _ _ _ _ => 1) - Mmass W x h d := by
    have := nuI_add (W := W) (x := x) (h := h) (d := d) (fun _ _ _ _ _ => (1 : ℝ))
      (fun r a b c e => -wM W x h d r a b c e)
    have h2 := nuI_smul (W := W) (x := x) (h := h) (d := d) (-1)
      (fun r a b c e => wM W x h d r a b c e)
    simp only [neg_one_mul] at h2
    simp only [← sub_eq_add_neg] at this
    rw [this, h2]; unfold Mmass; ring
  rw [eL] at hmono
  rw [nuI_add, nuI_add, nuI_add, nuI_add, nuI_add, nuI_smul, nuI_smul] at hmono
  -- the six terms
  have t1 := nuI_triple_le hx0 hh hhp hd (W := W)
  have t2 : nuI W x h d (fun _ a b _ e => Wi3 W a b e)
      = nuI W x h d (fun _ a b c _ => Wi3 W a b c) :=
    nuI_swap_ce _
  have t3 : nuI W x h d (fun _ a _ c e => Wi3 W a c e)
      = nuI W x h d (fun _ a b c _ => Wi3 W a b c) := by
    rw [nuI_swap_pairs]; simp only [← Wi3_rot]
  have t4 : nuI W x h d (fun _ _ b c e => Wi3 W b c e)
      = nuI W x h d (fun _ a b c _ => Wi3 W a b c) := by
    rw [nuI_swap_pairs]; simp only [← Wi3_rot]; exact nuI_swap_ce _
  have t5 : nuI W x h d (fun r a _ c _ => indR (Wle W x h d r a c)) ≤ d * lam W x h d := by
    rw [nuI_rac (g := fun r a c => indR (Wle W x h d r a c))]
    exact sum_psib_K_le hx0 hh hhp hd (fun _ _ _ => indR_nonneg _) indR_Wle_le
  have t6 : nuI W x h d (fun r a _ _ e => indR (Wle W x h d r a e))
      = nuI W x h d (fun r a _ c _ => indR (Wle W x h d r a c)) := nuI_swap_ce _
  rw [t2, t3, t4, t6] at hmono
  nlinarith

include hx0 hreg hh hhp in
theorem nuI_kab_le : nuI W x h d (fun _ a b _ _ => kn W x h a b) ≤ lam W x h d := by
  have hp := pmass_pos' hh hhp
  rw [nuI_rab (g := fun _ a b => kn W x h a b), lam_eq hp]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h1 := psin_le_one hx0 hreg hh hhp (d := d) r
  have hxx := mul_nonneg (mul_nonneg (mul_nonneg (hx0 r) (hx0 a)) (hx0 b)) (psi_nonneg (h := h)
    (d := d) hp r a b)
  have hk := kn_nonneg (W := W) hx0 hh a b
  nlinarith [mul_nonneg hxx hk]

include hx0 hreg hh hhp in
theorem nuI_kra_le : nuI W x h d (fun r a _ _ _ => kn W x h r a) ≤ lam W x h d := by
  have hp := pmass_pos' hh hhp
  rw [nuI_rab (g := fun r a _ => kn W x h r a), lam_eq_ra hp]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h1 := psin_le_one hx0 hreg hh hhp (d := d) r
  have hxx := mul_nonneg (mul_nonneg (mul_nonneg (hx0 r) (hx0 a)) (hx0 b)) (psi_nonneg (h := h)
    (d := d) hp r a b)
  have hk := kn_nonneg (W := W) hx0 hh r a
  nlinarith [mul_nonneg hxx hk]

include hx0 hreg hh hhp in
/-- A cross pair: `h⁻¹ ∫ ψ̄_r(a) ψ̄_r(c) K(a,c) ≤ λ_d`, by `2uv ≤ u² + v²` and (5.3). -/
theorem nuI_kac_le : nuI W x h d (fun _ a _ c _ => kn W x h a c) ≤ lam W x h d := by
  have hp := pmass_pos' hh hhp
  rw [nuI_rac (g := fun _ a c => kn W x h a c)]
  set P := fun r a => psib W x h d r a
  have hrow : ∀ a, ∑ c, x c * kn W x h a c = pmass 2 W x / h := by
    intro a; unfold kn
    rw [← regularK hreg a, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hcol : ∀ c, ∑ a, x a * kn W x h a c = pmass 2 W x / h := by
    intro c; rw [← hrow c]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [kn_comm]
  have hT1 : ∑ r, ∑ a, ∑ c, x r * x a * x c * (P r a ^ 2 / 2) * kn W x h a c
      = pmass 2 W x / h / 2 * ∑ r, ∑ a, x r * x a * P r a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hrow a, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hT2 : ∑ r, ∑ a, ∑ c, x r * x a * x c * (P r c ^ 2 / 2) * kn W x h a c
      = pmass 2 W x / h / 2 * ∑ r, ∑ a, x r * x a * P r a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hcol c, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hle : ∑ r, ∑ a, ∑ c, x r * x a * x c * (P r a * P r c) * kn W x h a c
      ≤ ∑ r, ∑ a, ∑ c, (x r * x a * x c * (P r a ^ 2 / 2) * kn W x h a c
          + x r * x a * x c * (P r c ^ 2 / 2) * kn W x h a c) := by
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun c _ => ?_
    have hxx := mul_nonneg (mul_nonneg (hx0 r) (hx0 a)) (hx0 c)
    have hk := kn_nonneg (W := W) hx0 hh a c
    have : P r a * P r c ≤ P r a ^ 2 / 2 + P r c ^ 2 / 2 := by
      nlinarith [sq_nonneg (P r a - P r c)]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hxx hk)]
  simp only [Finset.sum_add_distrib] at hle
  rw [hT1, hT2] at hle
  have h2 := psi2_le hx0 hh hhp (d := d)
  have hph : pmass 2 W x / h / 2 * (lam W x h d / h) * 2 = lam W x h d := by
    rw [← hhp]; field_simp
  have hpos : 0 ≤ pmass 2 W x / h / 2 := by positivity
  calc _ ≤ _ := hle
    _ ≤ pmass 2 W x / h / 2 * (lam W x h d / h) + pmass 2 W x / h / 2 * (lam W x h d / h) := by
        have := mul_le_mul_of_nonneg_left h2 hpos
        linarith
    _ = lam W x h d := by linarith [hph]

theorem Xio_nonneg (hx0' : ∀ i, 0 ≤ x i) (hh' : 0 < h) (a b c e : X) : 0 ≤ Xio W x h a b c e := by
  unfold Xio
  have := fun p q => kn_nonneg (W := W) hx0' hh' p q
  linarith [this a b, this a c, this a e, this b c, this b e, this c e]

theorem Xiv_nonneg (hx0' : ∀ i, 0 ≤ x i) (hh' : 0 < h) (r a b c e : X) :
    0 ≤ Xiv W x h r a b c e := by
  unfold Xiv
  have := fun p q => kn_nonneg (W := W) hx0' hh' p q
  linarith [this r a, this r b, this r c, this r e]

include hx0 hreg hh hhp in
/-- `∫ Ξ_o dν ≤ 6 λ_d`. -/
theorem nuI_Xio_le : nuI W x h d (fun _ a b c e => Xio W x h a b c e) ≤ 6 * lam W x h d := by
  unfold Xio
  rw [nuI_add, nuI_add, nuI_add, nuI_add, nuI_add]
  have k1 := nuI_kab_le hx0 hreg hh hhp (d := d)
  have k2 := nuI_kac_le hx0 hreg hh hhp (d := d)
  have k3 : nuI W x h d (fun _ a _ _ e => kn W x h a e)
      = nuI W x h d (fun _ a _ c _ => kn W x h a c) := nuI_swap_ce _
  have k4 : nuI W x h d (fun _ _ b c _ => kn W x h b c)
      = nuI W x h d (fun _ a _ c _ => kn W x h a c) := nuI_swap_ab _
  have k5 : nuI W x h d (fun _ _ b _ e => kn W x h b e)
      = nuI W x h d (fun _ a _ c _ => kn W x h a c) := by rw [nuI_swap_ab]; exact nuI_swap_ce _
  have k6 : nuI W x h d (fun _ _ _ c e => kn W x h c e)
      = nuI W x h d (fun _ a b _ _ => kn W x h a b) := nuI_swap_pairs _
  rw [k3, k4, k5, k6]
  linarith

include hx0 hreg hh hhp in
/-- `∫ Ξ_v dν ≤ 4 λ_d`. -/
theorem nuI_Xiv_le : nuI W x h d (fun r a b c e => Xiv W x h r a b c e) ≤ 4 * lam W x h d := by
  unfold Xiv
  rw [nuI_add, nuI_add, nuI_add]
  have k1 := nuI_kra_le hx0 hreg hh hhp (d := d)
  have k2 : nuI W x h d (fun r _ b _ _ => kn W x h r b)
      = nuI W x h d (fun r a _ _ _ => kn W x h r a) := nuI_swap_ab _
  have k3 : nuI W x h d (fun r _ _ c _ => kn W x h r c)
      = nuI W x h d (fun r a _ _ _ => kn W x h r a) := nuI_swap_pairs _
  have k4 : nuI W x h d (fun r _ _ _ e => kn W x h r e)
      = nuI W x h d (fun r a _ _ _ => kn W x h r a) := by rw [nuI_swap_pairs]; exact nuI_swap_ab _
  rw [k2, k3, k4]
  linarith

include hx0 hreg hh hhp in
/-- `∫ Ξ dν' ≤ ∫ Ξ dν ≤ 10 λ_d`, with `∫ Ξ_o dν' ≤ 6 λ_d` and `∫ Ξ_v dν' ≤ 4 λ_d`. -/
theorem Xi_le :
    nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xio W x h a b c e) ≤ 6 * lam W x h d ∧
      nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xiv W x h r a b c e)
        ≤ 4 * lam W x h d ∧
      nuI W x h d (fun r a b c e => wM W x h d r a b c e *
        (Xio W x h a b c e + Xiv W x h r a b c e)) ≤ 10 * lam W x h d := by
  have hp := pmass_pos' hh hhp
  have ho : nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xio W x h a b c e)
      ≤ 6 * lam W x h d := by
    refine le_trans (nuI_mono hx0 hp fun r a b c e h1 h2 => ?_)
      (nuI_Xio_le hx0 hreg hh hhp)
    have := Xio_nonneg (W := W) hx0 hh a b c e
    nlinarith [wM_le_one h1 h2, wM_nonneg h1 h2]
  have hv : nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xiv W x h r a b c e)
      ≤ 4 * lam W x h d := by
    refine le_trans (nuI_mono hx0 hp fun r a b c e h1 h2 => ?_)
      (nuI_Xiv_le hx0 hreg hh hhp)
    have := Xiv_nonneg (W := W) hx0 hh r a b c e
    nlinarith [wM_le_one h1 h2, wM_nonneg h1 h2]
  refine ⟨ho, hv, ?_⟩
  have e : nuI W x h d (fun r a b c e => wM W x h d r a b c e *
      (Xio W x h a b c e + Xiv W x h r a b c e))
      = nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xio W x h a b c e)
        + nuI W x h d (fun r a b c e => wM W x h d r a b c e * Xiv W x h r a b c e) := by
    rw [← nuI_add]; congr 1; funext r a b c e; ring
  rw [e]; linarith

theorem indR_kmax_perm (a b c : X) :
    indR (kmax W x h a c b ≤ d) = indR (kmax W x h a b c ≤ d) ∧
      indR (kmax W x h b c a ≤ d) = indR (kmax W x h a b c ≤ d) := by
  have e1 : kmax W x h a c b ≤ d ↔ kmax W x h a b c ≤ d := by
    rw [kmax_le_iff, kmax_le_iff, kn_comm c b]; tauto
  have e2 : kmax W x h b c a ≤ d ↔ kmax W x h a b c ≤ d := by
    rw [kmax_le_iff, kmax_le_iff, kn_comm b a, kn_comm c a]; tauto
  exact ⟨by rw [e1], by rw [e2]⟩

include hx0 hh hhp in
/-- `λ_d = E*[k(a,b) W^{≤d}] = (1/3) E*[σ 1{m ≤ d}]`. -/
theorem lam_third : lam W x h d = 1 / 3 * Estar W x (fun a b c =>
    (kn W x h a b + kn W x h a c + kn W x h b c) * indR (kmax W x h a b c ≤ d)) := by
  have hp := pmass_pos' hh hhp
  have key : ∀ a b c, W (unit a + unit b + unit c) →
      indR (Wle W x h d a b c) = indR (kmax W x h a b c ≤ d) := by
    intro a b c hw
    have : Wle W x h d a b c ↔ kmax W x h a b c ≤ d := by
      rw [kmax_le_iff]; unfold Wle; tauto
    rw [this]
  set g := fun a b c => indR (kmax W x h a b c ≤ d) with hg
  have hrot : ∀ a b c, g b c a = g a b c := fun a b c =>
    (indR_kmax_perm (W := W) (x := x) (h := h) (d := d) a b c).2
  have h1 : lam W x h d = Estar W x (fun a b c => kn W x h b c * g a b c) := by
    unfold lam
    exact le_antisymm (Estar_mono hx0 hp fun a b c hw => by rw [key a b c hw])
      (Estar_mono hx0 hp fun a b c hw => by rw [key a b c hw])
  have h2 : Estar W x (fun a b c => kn W x h a c * g a b c) = lam W x h d := by
    rw [h1, ← Estar_rot (W := W) (x := x) (fun a b c => kn W x h b c * g a b c)]
    congr 1; funext a b c; rw [kn_comm c a, hrot a b c]
  have h3 : Estar W x (fun a b c => kn W x h a b * g a b c) = lam W x h d := by
    rw [← h2, ← Estar_rot (W := W) (x := x) (fun a b c => kn W x h a c * g a b c)]
    congr 1; funext a b c; rw [kn_comm b a, hrot a b c]
  have e : (fun a b c => (kn W x h a b + kn W x h a c + kn W x h b c) * g a b c) = fun a b c =>
      kn W x h a b * g a b c + kn W x h a c * g a b c + kn W x h b c * g a b c := by
    funext a b c; ring
  change lam W x h d = 1 / 3 * Estar W x (fun a b c =>
    (kn W x h a b + kn W x h a c + kn W x h b c) * g a b c)
  rw [e, Estar_add, Estar_add, h2, h3, ← h1]
  ring

end lemma53



end

end Papers.turan_poisson_insertion
