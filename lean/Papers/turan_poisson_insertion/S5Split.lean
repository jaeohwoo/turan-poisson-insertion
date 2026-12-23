/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Triple

/-!
# Splitting a Poisson list by a threshold

This file replaces the uniform marks of the proof of Lemma 5.4 by the equivalent splitting
device. For a threshold `u ∈ [0,1]`, a list is a count vector `N` on the doubled label set
`X ⊕ X`: `N (inl k)` counts the positions of label `k` with mark at most `u` (the prefix,
`lowP N`) and `N (inr k)` those with mark above `u` (`highP N`). The positions of the list are
counted by `mergeP N = lowP N + highP N`. The split law is the product Poisson law with means
`u z x` and `(1-u) z x` (`ubar`), conditioned on `mergeP N` being feasible (the set `S2`).

Main results:
* `wt_ubar`: the split weight is `u^{|low|} (1-u)^{|high|}` times the unsplit coefficients;
* `numP_zero`, `numP_one`: at `u = 0` the prefix is empty; at `u = 1` the split law is the
  Gibbs list `μ_z`;
* `hasDerivAt_numP`: the derivative in `u` is an insertion at rate `z x` into the prefix;
* `partP_eq`: the split law has total mass `partition (lists 2 W) x z` for every `u ∈ [0,1]`.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Definitions -/

/-- Prefix counts (marks at most the threshold). -/
@[expose] def lowP (N : X ⊕ X → ℕ) : X → ℕ := fun k => N (Sum.inl k)

/-- Counts above the threshold. -/
@[expose] def highP (N : X ⊕ X → ℕ) : X → ℕ := fun k => N (Sum.inr k)

/-- The underlying list. -/
@[expose] def mergeP (N : X ⊕ X → ℕ) : X → ℕ := fun k => N (Sum.inl k) + N (Sum.inr k)

/-- A count vector placed in the prefix. -/
@[expose] def liftL (c : X → ℕ) : X ⊕ X → ℕ := Sum.elim c 0

/-- The split means `u z x` (prefix) and `(1-u) z x`. -/
@[expose] noncomputable def ubar (x : X → ℝ) (z u : ℝ) : X ⊕ X → ℝ :=
  Sum.elim (fun k => u * (z * x k)) (fun k => (1 - u) * (z * x k))

open Classical in
/-- Split lists whose underlying list is feasible. -/
@[expose] noncomputable def S2 (W : (X → ℕ) → Prop) : Finset (X ⊕ X → ℕ) :=
  (box 2).filter (fun N => mergeP N ∈ lists 2 W)

/-- The unnormalized split expectation of a function of the prefix. -/
@[expose] noncomputable def numP (W : (X → ℕ) → Prop) (x : X → ℝ) (z : ℝ)
    (F : (X → ℕ) → ℝ) (u : ℝ) : ℝ :=
  ∑ N ∈ S2 W, wt 1 (ubar x z u) N * F (lowP N)

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {z : ℝ}

/-! ### Elementary facts -/

omit [Fintype X] [DecidableEq X] in
theorem mergeP_eq (N : X ⊕ X → ℕ) : mergeP N = lowP N + highP N := rfl

omit [Fintype X] in
theorem lowP_add_inl (N : X ⊕ X → ℕ) (k : X) :
    lowP (N + unit (Sum.inl k)) = lowP N + unit k := by
  funext l; by_cases h : l = k
  · subst h; simp [lowP, unit]
  · simp [lowP, unit, h]

omit [Fintype X] in
theorem highP_add_inl (N : X ⊕ X → ℕ) (k : X) :
    highP (N + unit (Sum.inl k)) = highP N := by
  funext l; simp [highP, unit]

omit [Fintype X] in
theorem lowP_add_inr (N : X ⊕ X → ℕ) (k : X) :
    lowP (N + unit (Sum.inr k)) = lowP N := by
  funext l; simp [lowP, unit]

omit [Fintype X] in
theorem highP_add_inr (N : X ⊕ X → ℕ) (k : X) :
    highP (N + unit (Sum.inr k)) = highP N + unit k := by
  funext l; by_cases h : l = k
  · subst h; simp [highP, unit]
  · simp [highP, unit, h]

omit [Fintype X] in
theorem mergeP_add_inl (N : X ⊕ X → ℕ) (k : X) :
    mergeP (N + unit (Sum.inl k)) = mergeP N + unit k := by
  rw [mergeP_eq, mergeP_eq, lowP_add_inl, highP_add_inl]; abel

omit [Fintype X] in
theorem mergeP_add_inr (N : X ⊕ X → ℕ) (k : X) :
    mergeP (N + unit (Sum.inr k)) = mergeP N + unit k := by
  rw [mergeP_eq, mergeP_eq, lowP_add_inr, highP_add_inr]; abel

omit [Fintype X] [DecidableEq X] in
theorem mergeP_mono {N M : X ⊕ X → ℕ} (h : N ≤ M) : mergeP N ≤ mergeP M :=
  fun _ => Nat.add_le_add (h _) (h _)

omit [Fintype X] [DecidableEq X] in
theorem lowP_mono {N M : X ⊕ X → ℕ} (h : N ≤ M) : lowP N ≤ lowP M := fun _ => h _

omit [Fintype X] [DecidableEq X] in
theorem lowP_liftL (c : X → ℕ) : lowP (liftL c) = c := rfl

omit [Fintype X] [DecidableEq X] in
theorem highP_liftL (c : X → ℕ) : highP (liftL c) = 0 := rfl

omit [Fintype X] [DecidableEq X] in
theorem mergeP_liftL (c : X → ℕ) : mergeP (liftL c) = c := by
  funext k; simp [mergeP, liftL]

omit [Fintype X] [DecidableEq X] in
theorem lowP_add (N M : X ⊕ X → ℕ) : lowP (N + M) = lowP N + lowP M := rfl

omit [Fintype X] [DecidableEq X] in
theorem mergeP_add (N M : X ⊕ X → ℕ) : mergeP (N + M) = mergeP N + mergeP M := by
  funext k; simp only [mergeP, Pi.add_apply]; ring

omit [Fintype X] [DecidableEq X] in
theorem lowP_sub (N M : X ⊕ X → ℕ) : lowP (N - M) = lowP N - lowP M := rfl

omit [Fintype X] [DecidableEq X] in
theorem liftL_le_iff {c : X → ℕ} {N : X ⊕ X → ℕ} : liftL c ≤ N ↔ c ≤ lowP N := by
  constructor
  · intro h k; exact h (Sum.inl k)
  · intro h i
    cases i with
    | inl k => exact h k
    | inr k => simp [liftL]

theorem mem_S2 {N : X ⊕ X → ℕ} : N ∈ S2 W ↔ mergeP N ∈ lists 2 W := by
  classical
  unfold S2
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb := mem_box.1 (lists_subset_box h)
  refine mem_box.2 fun i => ?_
  cases i with
  | inl k => have := hb k; simp only [mergeP] at this; omega
  | inr k => have := hb k; simp only [mergeP] at this; omega

theorem S2_subset_box : S2 W ⊆ (box 2 : Finset (X ⊕ X → ℕ)) := by
  classical
  unfold S2
  exact Finset.filter_subset _ _

theorem S2_le (hdiag : ∀ i, W (Pi.single i 3)) {N M : X ⊕ X → ℕ} (hM : M ∈ S2 W)
    (h : N ≤ M) : N ∈ S2 W :=
  mem_S2.2 (lists_le hdiag (mem_S2.1 hM) (mergeP_mono h))

theorem S2_down_add (hdiag : ∀ i, W (Pi.single i 3)) (N D : X ⊕ X → ℕ) (h : N + D ∈ S2 W) :
    N ∈ S2 W :=
  S2_le hdiag h fun _ => Nat.le_add_right _ _

theorem zero_mem_S2 (hdiag : ∀ i, W (Pi.single i 3)) : (0 : X ⊕ X → ℕ) ∈ S2 W := by
  rw [mem_S2]
  have : mergeP (0 : X ⊕ X → ℕ) = 0 := by funext k; simp [mergeP]
  rw [this]; exact zero_mem_lists hdiag

theorem add_inl_mem_iff (N : X ⊕ X → ℕ) (k : X) :
    N + unit (Sum.inl k) ∈ S2 W ↔ mergeP N + unit k ∈ lists 2 W := by
  rw [mem_S2, mergeP_add_inl]

theorem add_inr_mem_iff (N : X ⊕ X → ℕ) (k : X) :
    N + unit (Sum.inr k) ∈ S2 W ↔ mergeP N + unit k ∈ lists 2 W := by
  rw [mem_S2, mergeP_add_inr]

omit [Fintype X] [DecidableEq X] in
theorem ubar_nonneg (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (i : X ⊕ X) : 0 ≤ ubar x z u i := by
  have := fun k => mul_nonneg hz (hx k)
  cases i with
  | inl k => exact mul_nonneg hu0 (this k)
  | inr k => exact mul_nonneg (by linarith) (this k)

/-! ### The split weight -/

omit [DecidableEq X] in
theorem prod_pow_mul_div (u : ℝ) (y : X → ℝ) (n : X → ℕ) :
    ∏ k, (1 * (u * y k)) ^ n k / ((n k).factorial : ℝ)
      = u ^ len n * wt 1 y n := by
  unfold wt len
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [one_mul, one_mul, mul_pow]
  ring

omit [DecidableEq X] in
/-- The split weight factorizes: `u^{|low|} (1-u)^{|high|}` times the unsplit coefficients. -/
theorem wt_ubar (u : ℝ) (N : X ⊕ X → ℕ) :
    wt 1 (ubar x z u) N = u ^ len (lowP N) * (1 - u) ^ len (highP N) *
      (wt 1 (fun k => z * x k) (lowP N) * wt 1 (fun k => z * x k) (highP N)) := by
  have e : wt 1 (ubar x z u) N
      = (∏ k, (1 * (u * (z * x k))) ^ lowP N k / ((lowP N k).factorial : ℝ)) *
        ∏ k, (1 * ((1 - u) * (z * x k))) ^ highP N k / ((highP N k).factorial : ℝ) := by
    unfold wt
    rw [Fintype.prod_sum_type]
    rfl
  rw [e, prod_pow_mul_div u (fun k => z * x k), prod_pow_mul_div (1 - u) (fun k => z * x k)]
  ring

omit [DecidableEq X] in
theorem wt_one_smul (n : X → ℕ) : wt 1 (fun k => z * x k) n = wt z x n := by
  unfold wt
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [one_mul]

/-! ### The endpoints -/

/-- At `u = 0` the prefix is empty. -/
theorem numP_zero (F : (X → ℕ) → ℝ) (hF : F 0 = 0) : numP W x z F 0 = 0 := by
  unfold numP
  refine Finset.sum_eq_zero fun N _ => ?_
  rw [wt_ubar]
  by_cases h : len (lowP N) = 0
  · rw [(len_eq_zero_iff _).1 h, hF, mul_zero]
  · rw [zero_pow h]; ring

/-- At `u = 1` the split law is the Gibbs list. -/
theorem numP_one (F : (X → ℕ) → ℝ) :
    numP W x z F 1 = ∑ n ∈ lists 2 W, wt z x n * F n := by
  classical
  unfold numP
  have hz : ∀ N ∈ S2 W, N ∉ (S2 W).filter (fun N => highP N = 0) →
      wt 1 (ubar x z 1) N * F (lowP N) = 0 := by
    intro N hN hnot
    have hh : highP N ≠ 0 := by
      intro h0; exact hnot (Finset.mem_filter.2 ⟨hN, h0⟩)
    rw [wt_ubar, sub_self, zero_pow (fun h => hh ((len_eq_zero_iff _).1 h))]
    ring
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hz]
  refine Finset.sum_nbij' lowP liftL ?_ ?_ ?_ ?_ ?_
  · intro N hN
    rw [Finset.mem_filter] at hN
    have := mem_S2.1 hN.1
    rw [mergeP_eq, hN.2, add_zero] at this
    exact this
  · intro n hn
    rw [Finset.mem_filter, mem_S2, mergeP_liftL]
    exact ⟨hn, highP_liftL n⟩
  · intro N hN
    rw [Finset.mem_filter] at hN
    funext i
    cases i with
    | inl k => rfl
    | inr k =>
      have := congrFun hN.2 k
      simp only [highP, Pi.zero_apply] at this
      simp [liftL, this]
  · intro n _; rfl
  · intro N hN
    rw [Finset.mem_filter] at hN
    rw [wt_ubar, hN.2, wt_one_smul, sub_self]
    simp [wt_zero, len]

/-! ### The derivative in the threshold -/

theorem pow_pred_eq (A : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (A : ℝ) * u ^ (A - 1) = A / u * u ^ A := by
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; field_simp

omit [DecidableEq X] in
theorem hasDerivAt_wt_ubar {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (N : X ⊕ X → ℕ) :
    HasDerivAt (fun v => wt 1 (ubar x z v) N)
      (((len (lowP N) : ℝ) / u - (len (highP N) : ℝ) / (1 - u)) * wt 1 (ubar x z u) N) u := by
  set A := len (lowP N)
  set B := len (highP N)
  set C := wt 1 (fun k => z * x k) (lowP N) * wt 1 (fun k => z * x k) (highP N)
  have hf : (fun v => wt 1 (ubar x z v) N) = fun v => v ^ A * (1 - v) ^ B * C := by
    funext v; exact wt_ubar v N
  rw [hf]
  have h1 := hasDerivAt_pow A u
  have h2 := (hasDerivAt_pow B (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)
  have h3 := (h1.mul h2).mul_const C
  refine h3.congr_deriv ?_
  have hu1' : 0 < 1 - u := by linarith
  have eA := pow_pred_eq A hu0.ne'
  have eB := pow_pred_eq B hu1'.ne'
  simp only [Function.comp_def] at *
  rw [eA]
  have : (B : ℝ) * (1 - u) ^ (B - 1) * -1 = -(B / (1 - u) * (1 - u) ^ B) := by rw [eB]; ring
  rw [this, show wt 1 (ubar x z u) N = u ^ A * (1 - u) ^ B * C from wt_ubar u N]
  ring

omit [DecidableEq X] in
theorem len_cast (n : X → ℕ) : (len n : ℝ) = ∑ k, (n k : ℝ) := by
  unfold len; push_cast; rfl

theorem sum_insert_inl (hdiag : ∀ i, W (Pi.single i 3)) (u : ℝ) (F : (X → ℕ) → ℝ) (k : X) :
    ∑ N ∈ S2 W, wt 1 (ubar x z u) N * ((N (Sum.inl k) : ℝ) * F (lowP N))
      = u * (z * x k) * ∑ M ∈ S2 W, wt 1 (ubar x z u) M *
        (if mergeP M + unit k ∈ lists 2 W then F (lowP M + unit k) else 0) := by
  have hS : ∀ n i, n + unit i ∈ S2 W → n ∈ S2 W := fun n i h => S2_down_add hdiag n _ h
  have h := insertion_single (S2 W) hS 1 (ubar x z u) (fun M i => F (lowP (M + unit i)))
    (Sum.inl k)
  have hL : ∑ N ∈ S2 W, wt 1 (ubar x z u) N * ((N (Sum.inl k) : ℝ) * F (lowP N))
      = ∑ N ∈ S2 W, wt 1 (ubar x z u) N * ((N (Sum.inl k) : ℝ) *
        F (lowP (N - unit (Sum.inl k) + unit (Sum.inl k)))) := by
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases hN : N (Sum.inl k) = 0
    · simp [hN]
    · rw [sub_unit_add_unit N _ (Nat.pos_of_ne_zero hN)]
  rw [hL, h]
  simp only [one_mul]
  change ubar x z u (Sum.inl k) * _ = _
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [add_inl_mem_iff, lowP_add_inl]

theorem sum_insert_inr (hdiag : ∀ i, W (Pi.single i 3)) (u : ℝ) (F : (X → ℕ) → ℝ) (k : X) :
    ∑ N ∈ S2 W, wt 1 (ubar x z u) N * ((N (Sum.inr k) : ℝ) * F (lowP N))
      = (1 - u) * (z * x k) * ∑ M ∈ S2 W, wt 1 (ubar x z u) M *
        (if mergeP M + unit k ∈ lists 2 W then F (lowP M) else 0) := by
  have hS : ∀ n i, n + unit i ∈ S2 W → n ∈ S2 W := fun n i h => S2_down_add hdiag n _ h
  have h := insertion_single (S2 W) hS 1 (ubar x z u) (fun M i => F (lowP (M + unit i)))
    (Sum.inr k)
  have hL : ∑ N ∈ S2 W, wt 1 (ubar x z u) N * ((N (Sum.inr k) : ℝ) * F (lowP N))
      = ∑ N ∈ S2 W, wt 1 (ubar x z u) N * ((N (Sum.inr k) : ℝ) *
        F (lowP (N - unit (Sum.inr k) + unit (Sum.inr k)))) := by
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases hN : N (Sum.inr k) = 0
    · simp [hN]
    · rw [sub_unit_add_unit N _ (Nat.pos_of_ne_zero hN)]
  rw [hL, h]
  simp only [one_mul]
  change ubar x z u (Sum.inr k) * _ = _
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [add_inr_mem_iff, lowP_add_inr]

/-- **The derivative in the threshold**: raising `u` inserts a position of law `z x` into the
prefix, `∂ᵤ E[F(low)] = z E[∑ₖ xₖ 1(feasible) (F(low + eₖ) - F(low))]` (unnormalized). -/
theorem hasDerivAt_numP (hdiag : ∀ i, W (Pi.single i 3)) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (F : (X → ℕ) → ℝ) :
    HasDerivAt (numP W x z F)
      (z * ∑ M ∈ S2 W, wt 1 (ubar x z u) M * ∑ k, x k *
        (indR (mergeP M + unit k ∈ lists 2 W) * (F (lowP M + unit k) - F (lowP M)))) u := by
  have hd : HasDerivAt (numP W x z F) (∑ N ∈ S2 W,
      ((len (lowP N) : ℝ) / u - (len (highP N) : ℝ) / (1 - u)) * wt 1 (ubar x z u) N *
        F (lowP N)) u := by
    unfold numP
    exact HasDerivAt.fun_sum fun N _ => (hasDerivAt_wt_ubar hu0 hu1 N).mul_const _
  refine hd.congr_deriv ?_
  have hu1' : (1 - u) ≠ 0 := by linarith
  have split : ∀ N : X ⊕ X → ℕ,
      ((len (lowP N) : ℝ) / u - (len (highP N) : ℝ) / (1 - u)) * wt 1 (ubar x z u) N *
        F (lowP N)
      = u⁻¹ * ∑ k, wt 1 (ubar x z u) N * ((N (Sum.inl k) : ℝ) * F (lowP N))
        - (1 - u)⁻¹ * ∑ k, wt 1 (ubar x z u) N * ((N (Sum.inr k) : ℝ) * F (lowP N)) := by
    intro N
    rw [len_cast, len_cast]
    simp only [lowP, highP, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl fun N _ => split N, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := S2 W)]
  simp only [sum_insert_inl hdiag, sum_insert_inr hdiag]
  have hu0' : u ≠ 0 := hu0.ne'
  have rhs : z * ∑ M ∈ S2 W, wt 1 (ubar x z u) M * ∑ k, x k *
        (indR (mergeP M + unit k ∈ lists 2 W) * (F (lowP M + unit k) - F (lowP M)))
      = ∑ k, z * x k * ∑ M ∈ S2 W, wt 1 (ubar x z u) M *
        (indR (mergeP M + unit k ∈ lists 2 W) * (F (lowP M + unit k) - F (lowP M))) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun M _ => ?_
    ring
  rw [rhs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun (k : X) _ => ?_
  have hAB : ∑ M ∈ S2 W, wt 1 (ubar x z u) M *
        (indR (mergeP M + unit k ∈ lists 2 W) * (F (lowP M + unit k) - F (lowP M)))
      = (∑ M ∈ S2 W, wt 1 (ubar x z u) M *
          (if mergeP M + unit k ∈ lists 2 W then F (lowP M + unit k) else 0))
        - ∑ M ∈ S2 W, wt 1 (ubar x z u) M *
          (if mergeP M + unit k ∈ lists 2 W then F (lowP M) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hm : mergeP M + unit k ∈ lists 2 W
    · rw [indR_of hm]; simp only [hm, ↓reduceIte]
      ring
    · rw [indR_of_not hm]; simp only [hm, ↓reduceIte]
      ring
  rw [hAB]
  field_simp

/-! ### Total mass -/

theorem continuous_numP (F : (X → ℕ) → ℝ) : Continuous (numP W x z F) := by
  unfold numP
  have : ∀ N : X ⊕ X → ℕ, (fun u => wt 1 (ubar x z u) N * F (lowP N))
      = fun u => u ^ len (lowP N) * (1 - u) ^ len (highP N) *
        (wt 1 (fun k => z * x k) (lowP N) * wt 1 (fun k => z * x k) (highP N)) * F (lowP N) := by
    intro N; funext u; rw [wt_ubar]
  refine continuous_finsetSum _ fun N _ => ?_
  rw [this N]
  fun_prop

/-- The split law has the mass of the Gibbs list for every threshold in `[0,1]`. -/
theorem partP_eq (hdiag : ∀ i, W (Pi.single i 3)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    partition (S2 W) (ubar x z u) 1 = partition (lists 2 W) x z := by
  have hpart : ∀ v, partition (S2 W) (ubar x z v) 1 = numP W x z (fun _ => 1) v := by
    intro v; unfold partition numP; simp
  have hone : numP W x z (fun _ => 1) 1 = partition (lists 2 W) x z := by
    rw [numP_one]; unfold partition; simp
  rw [hpart, ← hone]
  have hderiv : ∀ v ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt (numP W x z (fun _ => 1)) 0 (interior (Set.Icc (0 : ℝ) 1)) v := by
    intro v hv
    rw [interior_Icc] at hv
    have := hasDerivAt_numP (x := x) (z := z) hdiag hv.1 hv.2 (fun _ => 1)
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at this
    exact this.hasDerivWithinAt
  have hc := (continuous_numP (W := W) (x := x) (z := z) (fun _ => 1)).continuousOn
    (s := Set.Icc (0 : ℝ) 1)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hc hderiv
    (fun _ _ => le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hc hderiv
    (fun _ _ => le_rfl)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  exact le_antisymm (hmono hu h1 hu1) (hanti hu h1 hu1)

end

end Papers.turan_poisson_insertion
