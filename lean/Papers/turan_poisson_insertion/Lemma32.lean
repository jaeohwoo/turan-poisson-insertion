/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Flow
public import Papers.turan_poisson_insertion.Pattern

/-!
# Lemma 3.2 for the Gibbs list of a pattern

Fix a pattern `W` on a finite label set `X` (with the diagonal condition), a probability
vector `x` with full support, a scale `h > 0` and `ℓ ≥ 1`. The Gibbs list at `t > 0` has
activity `z = t / h`. With

* `w(t) = E U`, `q = 1 - w`, `u = t q'(t) = -t w'(t)`,
* `R(t) = ℓ! q / (t^ℓ w^ℓ)`,
* `P_del` the expected number of repairs, `Δ = ℓ q - P_del`,
* `V_res = min_ξ Var(U - ξ N)`, `D(t)` the probability of two disjoint link edges,

we prove every statement of Lemma 3.2 for `t > 0`:
`Δ ≥ ℓ D ≥ 0`, `w - u ≥ w^{ℓ+1}`, and
`-t R'(t) = ℓ! (w - u) / (t^ℓ w^{ℓ+1}) (Δ + z V_res) ≥ ℓ! ℓ D(t) / t^ℓ`,
together with the intermediate identities `Var N = z (w - u) > 0` and
`P_del = u + z Var U = u w / (w - u) + z V_res`.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ)

/-- `w(t) = E U` at activity `z = t / h`. -/
@[expose] noncomputable def wF (t : ℝ) : ℝ := expect (lists ℓ W) x (t / h) (ins (lists ℓ W) x)

/-- `u(t) = -Cov(N, U)`; by `hasDerivAt_wF` this is `-t w'(t) = t q'(t)`. -/
@[expose] noncomputable def uF (t : ℝ) : ℝ := -cov (lists ℓ W) x (t / h) lenR (ins (lists ℓ W) x)

/-- `R(t) = ℓ! q / (t^ℓ w^ℓ)`. -/
@[expose] noncomputable def RF (t : ℝ) : ℝ :=
  (ℓ.factorial : ℝ) * (1 - wF ℓ W x h t) / (t ^ ℓ * wF ℓ W x h t ^ ℓ)

/-- The expected number of repairs. -/
@[expose] noncomputable def PF (t : ℝ) : ℝ := expect (lists ℓ W) x (t / h) (pdel (lists ℓ W) x)

/-- The repair deficit `Δ = ℓ q - P_del`. -/
@[expose] noncomputable def ΔF (t : ℝ) : ℝ := ℓ * (1 - wF ℓ W x h t) - PF ℓ W x h t

/-- `D(t)`: the probability that the link of a fresh root has two disjoint edges. -/
@[expose] noncomputable def DF (t : ℝ) : ℝ :=
  expect (lists ℓ W) x (t / h) (disj (ℓ := ℓ) (W := W) x)

/-- `V_res = Var U - Cov(N,U)² / Var N`. -/
@[expose] noncomputable def VresF (t : ℝ) : ℝ :=
  var (lists ℓ W) x (t / h) (ins (lists ℓ W) x)
    - cov (lists ℓ W) x (t / h) lenR (ins (lists ℓ W) x) ^ 2 / var (lists ℓ W) x (t / h) lenR

variable {ℓ W x h}

section

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1) (hh : 0 < h) {t : ℝ} (ht : 0 < t)

include hdiag hx hh ht in
theorem partition_lists_pos : 0 < partition (lists ℓ W) x (t / h) :=
  partition_pos _ x (div_pos ht hh).le (fun i => (hx i).le) (zero_mem_lists hdiag)

include hdiag hx hh ht in
/-- `w'(t) = -u(t) / t`, i.e. `u = -t w'(t)`. -/
theorem hasDerivAt_wF : HasDerivAt (fun s => wF ℓ W x h s) (-uF ℓ W x h t / t) t := by
  have hz : t / h ≠ 0 := (div_pos ht hh).ne'
  have h1 := hasDerivAt_expect (lists ℓ W) x (ins (lists ℓ W) x) hz
    (partition_lists_pos hdiag hx hh ht).ne'
  have h2 := h1.comp t ((hasDerivAt_id t).div_const h)
  refine h2.congr_deriv ?_
  unfold uF
  field_simp

include hdiag hx in
theorem var_nonneg' (z : ℝ) (hz : 0 ≤ z) (f : (X → ℕ) → ℝ) : 0 ≤ var (lists ℓ W) x z f := by
  have hZ := partition_pos (lists ℓ W) x hz (fun i => (hx i).le) (zero_mem_lists hdiag)
  rw [var_eq_expect_sq _ _ z hZ.ne']
  exact expect_nonneg hz (fun i => (hx i).le) hZ fun n _ => sq_nonneg _

include hdiag in
/-- `Var N = z (w - u)`. -/
theorem var_len_eq :
    var (lists ℓ W) x (t / h) lenR = t / h * (wF ℓ W x h t - uF ℓ W x h t) := by
  rw [var_len (lists_down hdiag) (t / h)]
  unfold wF uF
  ring

include hdiag hℓ hx hsum hh ht in
/-- `Var N > 0`, hence `w - u > 0`. -/
theorem w_sub_u_pos : 0 < wF ℓ W x h t - uF ℓ W x h t := by
  obtain ⟨i⟩ : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hsum
  have hv := var_len_pos (div_pos ht hh) hx (zero_mem_lists hdiag) i (unit_mem_lists hdiag hℓ i)
  rw [var_len_eq hdiag] at hv
  exact pos_of_mul_pos_right hv (div_pos ht hh).le

include hdiag in
/-- `P_del = u + z Var U`. -/
theorem pdel_eq :
    PF ℓ W x h t = uF ℓ W x h t + t / h * var (lists ℓ W) x (t / h) (ins (lists ℓ W) x) := by
  unfold PF uF
  rw [expect_pdel (lists_down hdiag) (t / h)]
  ring

include hdiag hℓ hx hsum hh ht in
/-- Equation (3.4): `P_del = u w / (w - u) + z V_res`. -/
theorem pdel_eq_vres :
    PF ℓ W x h t = uF ℓ W x h t * wF ℓ W x h t / (wF ℓ W x h t - uF ℓ W x h t)
      + t / h * VresF ℓ W x h t := by
  rw [pdel_eq hdiag,
    pdel_formula (t / h) (wF ℓ W x h t) (uF ℓ W x h t) _ (div_pos ht hh)
      (w_sub_u_pos hdiag hℓ hx hsum hh ht)]
  unfold VresF
  rw [var_len_eq hdiag]
  congr 3
  unfold uF
  ring

include hdiag hℓ hx hsum hh ht in
/-- `V_res = min_ξ Var(U - ξ N)`. -/
theorem vres_isLeast :
    IsLeast (Set.range fun ξ : ℝ =>
      var (lists ℓ W) x (t / h) (fun n => ins (lists ℓ W) x n - ξ * lenR n)) (VresF ℓ W x h t) := by
  have hvN : 0 < var (lists ℓ W) x (t / h) lenR := by
    rw [var_len_eq hdiag]
    exact mul_pos (div_pos ht hh) (w_sub_u_pos hdiag hℓ hx hsum hh ht)
  obtain ⟨hmin, heq⟩ := regression_min (var (lists ℓ W) x (t / h) lenR)
    (cov (lists ℓ W) x (t / h) lenR (ins (lists ℓ W) x))
    (var (lists ℓ W) x (t / h) (ins (lists ℓ W) x)) hvN
  refine ⟨⟨cov (lists ℓ W) x (t / h) lenR (ins (lists ℓ W) x) / var (lists ℓ W) x (t / h) lenR,
    ?_⟩, ?_⟩
  · simp only
    rw [var_sub_smul]
    exact heq
  · rintro _ ⟨ξ, rfl⟩
    simp only
    rw [var_sub_smul]
    exact hmin ξ

include hdiag hℓ hx hsum hh ht in
theorem vres_nonneg : 0 ≤ VresF ℓ W x h t := by
  obtain ⟨⟨ξ, hξ⟩, -⟩ := vres_isLeast hdiag hℓ hx hsum hh ht
  rw [← hξ]
  exact var_nonneg' hdiag hx _ (div_pos ht hh).le _

include hdiag hx hsum hh ht in
/-- **`Δ ≥ ℓ D ≥ 0`**. -/
theorem delta_ge_D : ℓ * DF ℓ W x h t ≤ ΔF ℓ W x h t ∧ 0 ≤ DF ℓ W x h t := by
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  refine ⟨?_, ?_⟩
  · unfold DF ΔF PF wF
    exact delta_ge hdiag x hx0 hsum hz
  · unfold DF
    exact expect_nonneg hz hx0 (partition_lists_pos hdiag hx hh ht) fun n _ => disj_nonneg x hx0 n

include hdiag hℓ hx hsum hh ht in
theorem wF_pos : 0 < wF ℓ W x h t :=
  expect_ins_pos (div_pos ht hh).le (fun i => (hx i).le) hsum (zero_mem_lists hdiag)
    (unit_mem_lists hdiag hℓ)

include hdiag hx hsum hh ht in
theorem wF_le_one : wF ℓ W x h t ≤ 1 :=
  expect_ins_le_one (div_pos ht hh).le (fun i => (hx i).le) hsum (zero_mem_lists hdiag)

include hdiag hℓ hx hsum hh ht in
/-- **`w - u ≥ w^{ℓ+1}`**. -/
theorem w_sub_u_ge_pow : wF ℓ W x h t ^ (ℓ + 1) ≤ wF ℓ W x h t - uF ℓ W x h t := by
  refine w_sub_u_ge ℓ hℓ _ _ (wF_pos hdiag hℓ hx hsum hh ht) (wF_le_one hdiag hx hsum hh ht)
    (w_sub_u_pos hdiag hℓ hx hsum hh ht) ?_
  have h1 := pdel_eq_vres hdiag hℓ hx hsum hh ht
  have h2 := delta_ge_D hdiag hx hsum hh ht
  have h3 := vres_nonneg hdiag hℓ hx hsum hh ht
  have h4 : 0 ≤ t / h * VresF ℓ W x h t := mul_nonneg (div_pos ht hh).le h3
  unfold ΔF at h2
  have : (0 : ℝ) ≤ ℓ * DF ℓ W x h t := mul_nonneg (Nat.cast_nonneg _) h2.2
  linarith [h2.1]

include hdiag hℓ hx hsum hh ht in
/-- **Lemma 3.2, equation (3.3)**: `R` is differentiable at `t` and
`-t R'(t) = ℓ! (w - u) / (t^ℓ w^{ℓ+1}) (Δ + z V_res) ≥ ℓ! ℓ D(t) / t^ℓ`. -/
theorem lemma_3_2 :
    ∃ R' : ℝ, HasDerivAt (fun s => RF ℓ W x h s) R' t ∧
      -t * R' = (ℓ.factorial : ℝ) * (wF ℓ W x h t - uF ℓ W x h t)
          / (t ^ ℓ * wF ℓ W x h t ^ (ℓ + 1)) * (ΔF ℓ W x h t + t / h * VresF ℓ W x h t) ∧
      (ℓ.factorial : ℝ) * ℓ * DF ℓ W x h t / t ^ ℓ ≤ -t * R' := by
  have hw := wF_pos hdiag hℓ hx hsum hh ht
  have hwu := w_sub_u_pos hdiag hℓ hx hsum hh ht
  have hu : -t * (-uF ℓ W x h t / t) = uF ℓ W x h t := by field_simp
  have hwu' : 0 < wF ℓ W x h t - -t * (-uF ℓ W x h t / t) := by rwa [hu]
  obtain ⟨R', hR, hid⟩ := flow_identity ℓ (t / h) (VresF ℓ W x h t) ht hw hwu'
    (hasDerivAt_wF hdiag hx hh ht)
  rw [hu, ← pdel_eq_vres hdiag hℓ hx hsum hh ht] at hid
  have hid' : -t * R' = (ℓ.factorial : ℝ) * (wF ℓ W x h t - uF ℓ W x h t)
      / (t ^ ℓ * wF ℓ W x h t ^ (ℓ + 1)) * (ΔF ℓ W x h t + t / h * VresF ℓ W x h t) := by
    rw [hid]; rfl
  refine ⟨R', hR, hid', ?_⟩
  rw [hid']
  -- lower bound
  have hK : 1 ≤ (wF ℓ W x h t - uF ℓ W x h t) / wF ℓ W x h t ^ (ℓ + 1) := by
    rw [le_div_iff₀ (by positivity)]
    simpa using w_sub_u_ge_pow hdiag hℓ hx hsum hh ht
  have hD := delta_ge_D hdiag hx hsum hh ht
  have hB : (ℓ : ℝ) * DF ℓ W x h t ≤ ΔF ℓ W x h t + t / h * VresF ℓ W x h t := by
    have := mul_nonneg (div_pos ht hh).le (vres_nonneg hdiag hℓ hx hsum hh ht)
    linarith [hD.1]
  have hB0 : 0 ≤ (ℓ : ℝ) * DF ℓ W x h t := mul_nonneg (Nat.cast_nonneg _) hD.2
  have hA : 0 < (ℓ.factorial : ℝ) / t ^ ℓ := by positivity
  have e1 : (ℓ.factorial : ℝ) * (wF ℓ W x h t - uF ℓ W x h t) / (t ^ ℓ * wF ℓ W x h t ^ (ℓ + 1))
      = (ℓ.factorial : ℝ) / t ^ ℓ *
        ((wF ℓ W x h t - uF ℓ W x h t) / wF ℓ W x h t ^ (ℓ + 1)) := by
    field_simp
  have e2 : (ℓ.factorial : ℝ) * ℓ * DF ℓ W x h t / t ^ ℓ
      = (ℓ.factorial : ℝ) / t ^ ℓ * (1 * (ℓ * DF ℓ W x h t)) := by
    field_simp
  rw [e1, e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  exact mul_le_mul hK hB hB0 (by linarith)

end

end

end Papers.turan_poisson_insertion
