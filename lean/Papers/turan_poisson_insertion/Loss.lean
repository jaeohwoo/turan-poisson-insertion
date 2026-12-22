/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Iterated

/-!
# Failure of tuples and the loss inequality (3.6)

For a multiset `c` of labels, `Z_t(c) = μ_t(n + c feasible)` is the probability that the labels
of `c` can be inserted simultaneously. With the edge Palm law `P*` of density `W / p`,
`L(t) = E*[1 - Z_t(X₁, …, X_ℓ)]` is the probability that `ℓ` coordinates of a Palm edge cannot
be inserted simultaneously; in count form
`L(t) = p⁻¹ ∫ (∫ W(c + a) da) (1 - Z_t(c)) dx^{⊗ℓ}(c)`.

Main results:
* `one_sub_wF_le`: `q ≤ (t^ℓ/ℓ!) (1 - L(t))`, the first inequality of (3.6);
* `RF_antitoneOn`, `RF_le_one`, `RF_inf_le`: `R` is nonincreasing on `(0, ∞)`, `R ≤ 1`, and
  `ℓ!/(A^ℓ p) ≤ R(s)`;
* `one_sub_RF_ge`: `1 - R(t) ≥ L(t) - ℓ t^ℓ/ℓ!`, the second inequality of (3.6);
* `LFk_le`: for `k ≤ ℓ` the failure probability of `k` Palm coordinates is at most `L(t)`.
-/

namespace Papers.turan_poisson_insertion

open Finset Filter Topology Set

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Down-closure -/

section down

variable {ℓ : ℕ} {W : (X → ℕ) → Prop}

theorem lists_down_add (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (n d : X → ℕ)
    (h : n + d ∈ lists ℓ W) : n ∈ lists ℓ W := by
  rw [mem_lists hdiag] at h ⊢
  intro m hm hlen
  exact h m (hm.trans fun j => Nat.le_add_right _ _) hlen

end down

variable (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ)

/-- `Z_t(c)`: the probability that the multiset `c` can be inserted into the Gibbs list. -/
@[expose] noncomputable def ZF (t : ℝ) (c : X → ℕ) : ℝ :=
  expect (lists ℓ W) x (t / h) (fun n => if n + c ∈ lists ℓ W then 1 else 0)

open Classical in
/-- The indicator of a forbidden multiset. -/
@[expose] noncomputable def Wi (e : X → ℕ) : ℝ := if W e then 1 else 0

/-- `p⁻¹ ∫ K_{r-k}(c) (1 - Z_t(c)) dc`: the failure probability of `k` Palm coordinates,
where `K_{r-k}(c) = ∫ W(c + d) dx^{⊗(r-k)}(d)`. -/
@[expose] noncomputable def LFk (k : ℕ) (t : ℝ) : ℝ :=
  tint x k (fun c => tint x (ℓ + 1 - k) (fun d => Wi W (c + d)) * (1 - ZF ℓ W x h t c))
    / pmass ℓ W x

/-- `L(t) = E*[1 - Z_t(X₁, …, X_ℓ)]`. -/
noncomputable abbrev LF (t : ℝ) : ℝ := LFk ℓ W x h ℓ t

variable {ℓ W x h}

omit [Fintype X] [DecidableEq X] in
theorem Wi_nonneg (e : X → ℕ) : 0 ≤ Wi W e := by
  unfold Wi; split_ifs <;> norm_num

omit [Fintype X] [DecidableEq X] in
theorem Wi_le_one (e : X → ℕ) : Wi W e ≤ 1 := by
  unfold Wi; split_ifs <;> norm_num

theorem pmass_eq_tint : pmass ℓ W x = tint x (ℓ + 1) (Wi W) := rfl

theorem regular_tint (hreg : Regular ℓ W x) (a : X) :
    tint x ℓ (fun c => Wi W (c + unit a)) = pmass ℓ W x := hreg a

section basic

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1) (hh : 0 < h)

include hdiag hx hh in
theorem ZF_nonneg {t : ℝ} (ht : 0 < t) (c : X → ℕ) : 0 ≤ ZF ℓ W x h t c :=
  expect_nonneg (div_pos ht hh).le (fun i => (hx i).le) (partition_lists_pos hdiag hx hh ht)
    fun n _ => by split_ifs <;> norm_num

include hdiag hx hh in
theorem ZF_le_one {t : ℝ} (ht : 0 < t) (c : X → ℕ) : ZF ℓ W x h t c ≤ 1 := by
  have hZ := partition_lists_pos hdiag hx hh ht
  calc ZF ℓ W x h t c ≤ expect (lists ℓ W) x (t / h) (fun _ => 1) :=
        expect_mono (div_pos ht hh).le (fun i => (hx i).le) hZ fun n _ => by
          split_ifs <;> norm_num
    _ = 1 := expect_const 1 hZ.ne'

include hdiag hx hh in
theorem ZF_anti {t : ℝ} (ht : 0 < t) {c c' : X → ℕ} (hc : c ≤ c') :
    ZF ℓ W x h t c' ≤ ZF ℓ W x h t c := by
  refine expect_mono (div_pos ht hh).le (fun i => (hx i).le)
    (partition_lists_pos hdiag hx hh ht) fun n _ => ?_
  by_cases h1 : n + c' ∈ lists ℓ W
  · have : n + c ∈ lists ℓ W := by
      have e : n + c' = (n + c) + (c' - c) := by
        funext i; have : c i ≤ c' i := hc i; simp only [Pi.add_apply, Pi.sub_apply]; omega
      rw [e] at h1
      exact lists_down_add hdiag _ _ h1
    simp [h1, this]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> norm_num

include hsum in
theorem tint_V (hreg : Regular ℓ W x) :
    tint x ℓ (fun c => tint x 1 (fun d => Wi W (c + d))) = pmass ℓ W x := by
  simp_rw [tint_one]
  unfold tint
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : X, ∑ y : Fin ℓ → X, (∏ i, x (y i)) * (x a * Wi W (cnt y + unit a))
      = x a * pmass ℓ W x := by
    intro a
    rw [← regular_tint hreg a]
    unfold tint
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  simp_rw [this, ← Finset.sum_mul, hsum, one_mul]

end basic

/-! ### The first inequality of (3.6) -/

section loss

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1) (hh : 0 < h) (hreg : Regular ℓ W x) (hhp : h ^ ℓ = pmass ℓ W x)

include hdiag in
/-- A failing root has a link edge, whose `ℓ!` orderings are counted by the falling factorial. -/
theorem factorial_fail_le {n : X → ℕ} (hn : n ∈ lists ℓ W) (a : X) :
    (ℓ.factorial : ℝ) * (if n + unit a ∉ lists ℓ W then 1 else 0)
      ≤ ∑ y : Fin ℓ → X, (descProd n (cnt y) : ℝ) * Wi W (cnt y + unit a) := by
  by_cases hf : n + unit a ∈ lists ℓ W
  · simp only [hf, not_true_eq_false, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (Wi_nonneg _)
  · simp only [hf, not_false_eq_true, ↓reduceIte, mul_one]
    obtain ⟨b, hbn, hbl, hW⟩ := fail_has_edge hdiag hn hf
    exact factorial_le_sum_descProd hbn hbl (fun c => Wi W (c + unit a)) (fun c => Wi_nonneg _)
      (by simp [Wi, hW])

include hdiag hx hsum hh hreg hhp in
/-- **(3.6), first inequality**: `q ≤ (t^ℓ / ℓ!) (1 - L(t))`. -/
theorem one_sub_wF_le {t : ℝ} (ht : 0 < t) :
    1 - wF ℓ W x h t ≤ t ^ ℓ / ℓ.factorial * (1 - LF ℓ W x h t) := by
  classical
  set S := lists ℓ W
  set z := t / h with hz
  have hz0 : 0 ≤ z := (div_pos ht hh).le
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hZ := partition_lists_pos hdiag hx hh ht
  have hdown : ∀ n d, n + d ∈ S → n ∈ S := lists_down_add hdiag
  -- `1 - w` as an expectation
  have hq : 1 - wF ℓ W x h t
      = expect S x z (fun n => ∑ a, x a * (if n + unit a ∉ S then 1 else 0)) := by
    have e : expect S x z (fun n => ∑ a, x a * (if n + unit a ∉ S then 1 else 0))
        = expect S x z (fun n => 1 * (fun _ => (1 : ℝ)) n + (-1) * ins S x n + 0 * ins S x n) :=
      expect_congr fun n _ => by rw [← one_sub_ins x hsum]; ring
    rw [e, expect_comb, expect_const 1 hZ.ne']
    unfold wF; ring
  -- the pointwise counting bound
  have hpt : ∀ n ∈ S, (ℓ.factorial : ℝ) * ∑ a, x a * (if n + unit a ∉ S then 1 else 0)
      ≤ ∑ a, x a * ∑ y : Fin ℓ → X, (descProd n (cnt y) : ℝ) * Wi W (cnt y + unit a) := by
    intro n hn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := factorial_fail_le hdiag hn a
    nlinarith [hx0 a]
  -- expectation of the right side
  have hE : ∀ a (y : Fin ℓ → X), expect S x z (fun n => (descProd n (cnt y) : ℝ)
        * Wi W (cnt y + unit a))
      = z ^ ℓ * (∏ k, x (y k)) * (Wi W (cnt y + unit a) * ZF ℓ W x h t (cnt y)) := by
    intro a y
    have := expect_descProd (x := x) hdown z (cnt y) (fun _ => Wi W (cnt y + unit a))
    rw [len_cnt, prod_pow_cnt] at this
    rw [this]
    unfold ZF
    rw [← hz, ← expect_mul_left (S := S) (x := x) (z := z) (Wi W (cnt y + unit a))]
    congr 1
    exact expect_congr (fun n _ => by split_ifs <;> ring)
  have hR : expect S x z (fun n => ∑ a, x a * ∑ y : Fin ℓ → X,
        (descProd n (cnt y) : ℝ) * Wi W (cnt y + unit a))
      = z ^ ℓ * tint x ℓ (fun c => tint x 1 (fun d => Wi W (c + d)) * ZF ℓ W x h t c) := by
    rw [expect_sum]
    simp_rw [expect_mul_left, expect_sum, hE]
    simp_rw [tint_one]
    unfold tint
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hmono := expect_mono hz0 hx0 hZ hpt
  rw [expect_mul_left, hR, ← hq] at hmono
  -- `∫ V Z = p (1 - L)`
  have hp : 0 < pmass ℓ W x := hhp ▸ pow_pos hh ℓ
  have hVZ : tint x ℓ (fun c => tint x 1 (fun d => Wi W (c + d)) * ZF ℓ W x h t c)
      = pmass ℓ W x * (1 - LF ℓ W x h t) := by
    have e1 : tint x ℓ (fun c => tint x 1 (fun d => Wi W (c + d)) * ZF ℓ W x h t c)
        = tint x ℓ (fun c => tint x 1 (fun d => Wi W (c + d)))
          - tint x ℓ (fun c => tint x 1 (fun d => Wi W (c + d)) * (1 - ZF ℓ W x h t c)) := by
      rw [← tint_sub_fun]
      congr 1; funext c; ring
    rw [e1, tint_V hsum hreg]
    unfold LF LFk
    rw [Nat.add_sub_cancel_left]
    field_simp
  rw [hVZ] at hmono
  have hzp : z ^ ℓ * pmass ℓ W x = t ^ ℓ := by
    rw [← hhp, hz, div_pow, div_mul_cancel₀ _ (pow_pos hh ℓ).ne']
  have hf : (0 : ℝ) < ℓ.factorial := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hf, ← hzp]
  nlinarith

end loss

/-! ### Monotonicity of `R` -/

section mono

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1) (hh : 0 < h)

include hdiag hℓ hx hsum hh in
theorem RF_hasDerivAt_nonpos {t : ℝ} (ht : 0 < t) :
    ∃ R', HasDerivAt (fun s => RF ℓ W x h s) R' t ∧ R' ≤ 0 := by
  obtain ⟨R', hR, -, hb⟩ := lemma_3_2 hdiag hℓ hx hsum hh ht
  refine ⟨R', hR, ?_⟩
  have hD := (delta_ge_D hdiag hx hsum hh ht).2
  have : 0 ≤ (ℓ.factorial : ℝ) * ℓ * DF ℓ W x h t / t ^ ℓ := by positivity
  nlinarith

include hdiag hℓ hx hsum hh in
theorem RF_antitoneOn : AntitoneOn (fun s => RF ℓ W x h s) (Set.Ioi 0) := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => RF ℓ W x h s)
      (deriv (fun s => RF ℓ W x h s) t) t := by
    intro t ht
    obtain ⟨R', hR, -⟩ := RF_hasDerivAt_nonpos hdiag hℓ hx hsum hh (t := t) ht
    rw [hR.deriv]; exact hR
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    obtain ⟨R', hR, hneg⟩ := RF_hasDerivAt_nonpos hdiag hℓ hx hsum hh (t := t) ht
    rw [hR.deriv]; exact hneg

include hdiag hℓ hx hsum hh in
/-- `R ≤ 1` on `(0, ∞)`. -/
theorem RF_le_one (hreg : Regular ℓ W x) (hhp : h ^ ℓ = pmass ℓ W x) {t : ℝ} (ht : 0 < t) :
    RF ℓ W x h t ≤ 1 := by
  have hlim := tendsto_RF_zero hdiag hℓ hx hsum hreg hh hhp
  refine ge_of_tendsto hlim ?_
  have : Set.Ioo (0 : ℝ) t ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT ht
  filter_upwards [this] with s hs
  exact RF_antitoneOn hdiag hℓ hx hsum hh (show s ∈ Set.Ioi 0 from hs.1)
    (show t ∈ Set.Ioi 0 from ht) hs.2.le

include hdiag hℓ hx hsum hh in
/-- `ℓ!/(A^ℓ p) = R(∞) ≤ R(s)`. -/
theorem RF_inf_le (hhp : h ^ ℓ = pmass ℓ W x) {s : ℝ} (hs : 0 < s) :
    (ℓ.factorial : ℝ) / ((Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x) ≤ RF ℓ W x h s := by
  have hlim := tendsto_RF_atTop hdiag hℓ hx hsum hh hhp
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact RF_antitoneOn hdiag hℓ hx hsum hh (show s ∈ Set.Ioi 0 from hs)
    (show t ∈ Set.Ioi 0 from lt_of_lt_of_le hs ht) ht

end mono

/-! ### The second inequality of (3.6) -/

section loss2

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1) (hh : 0 < h) (hreg : Regular ℓ W x) (hhp : h ^ ℓ = pmass ℓ W x)

include hdiag hx hh hhp in
theorem LFk_nonneg (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ LFk ℓ W x h k t := by
  have hp : 0 < pmass ℓ W x := hhp ▸ pow_pos hh ℓ
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  unfold LFk
  refine div_nonneg (tint_nonneg x hx0 fun c _ => mul_nonneg ?_ ?_) hp.le
  · exact tint_nonneg x hx0 fun d _ => Wi_nonneg _
  · linarith [ZF_le_one hdiag hx hh ht c]

include hdiag hℓ hx hsum hh hreg hhp in
/-- **(3.6), second inequality**: `1 - R(t) ≥ L(t) - ℓ t^ℓ / ℓ!`. -/
theorem one_sub_RF_ge {t : ℝ} (ht : 0 < t) :
    LF ℓ W x h t - ℓ * t ^ ℓ / ℓ.factorial ≤ 1 - RF ℓ W x h t := by
  have hw := wF_pos hdiag hℓ hx hsum hh ht
  have hw1 := wF_le_one hdiag hx hsum hh ht
  have hq := one_sub_wF_le hdiag hx hsum hh hreg hhp ht
  have hL0 := LFk_nonneg hdiag hx hh hhp ℓ ht
  have hR1 := RF_le_one hdiag hℓ hx hsum hh hreg hhp ht
  have hf : (0 : ℝ) < ℓ.factorial := by positivity
  have htl : 0 < t ^ ℓ := pow_pos ht ℓ
  have hwl : 0 < wF ℓ W x h t ^ ℓ := pow_pos hw ℓ
  have hRw : RF ℓ W x h t * wF ℓ W x h t ^ ℓ
      = ℓ.factorial * (1 - wF ℓ W x h t) / t ^ ℓ := by
    unfold RF; field_simp
  have hR0 : 0 ≤ RF ℓ W x h t := by
    unfold RF
    have : 0 ≤ 1 - wF ℓ W x h t := by linarith
    positivity
  set w := wF ℓ W x h t
  set L := LF ℓ W x h t
  set R := RF ℓ W x h t
  have h1 : R * w ^ ℓ ≤ 1 - L := by
    rw [hRw, div_le_iff₀ htl]
    have := mul_le_mul_of_nonneg_left hq hf.le
    rw [show (ℓ.factorial : ℝ) * (t ^ ℓ / ℓ.factorial * (1 - L)) = (1 - L) * t ^ ℓ by
      field_simp] at this
    linarith
  have hbern : 1 - w ^ ℓ ≤ ℓ * (1 - w) := by
    have := one_add_mul_le_pow (a := -(1 - w)) (by linarith) ℓ
    rw [show 1 + -(1 - w) = w by ring] at this
    linarith
  have hwl1 : w ^ ℓ ≤ 1 := pow_le_one₀ hw.le hw1
  have hq' : 1 - w ≤ t ^ ℓ / ℓ.factorial := by
    have : t ^ ℓ / ℓ.factorial * (1 - L) ≤ t ^ ℓ / ℓ.factorial := by
      have : 0 ≤ t ^ ℓ / ℓ.factorial := by positivity
      nlinarith
    linarith
  have h2 : R * (1 - w ^ ℓ) ≤ 1 - w ^ ℓ := by
    have : 0 ≤ 1 - w ^ ℓ := by linarith
    nlinarith
  have h3 : (ℓ : ℝ) * (1 - w) ≤ ℓ * t ^ ℓ / ℓ.factorial := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)
  nlinarith

include hdiag hx hh hhp in
/-- For `k ≤ ℓ` the failure probability of `k` Palm coordinates is at most `L(t)`. -/
theorem LFk_le {k : ℕ} (hk : k ≤ ℓ) {t : ℝ} (ht : 0 < t) :
    LFk ℓ W x h k t ≤ LF ℓ W x h t := by
  have hp : 0 < pmass ℓ W x := hhp ▸ pow_pos hh ℓ
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  unfold LF LFk
  refine div_le_div_of_nonneg_right ?_ hp.le
  have e1 : ℓ + 1 - k = (ℓ - k) + 1 := by omega
  rw [e1, Nat.add_sub_cancel_left]
  have e2 : ∀ c, tint x (ℓ - k + 1) (fun d => Wi W (c + d))
      = tint x (ℓ - k) (fun d₁ => tint x 1 (fun d₂ => Wi W (c + (d₁ + d₂)))) :=
    fun c => tint_add x (ℓ - k) 1 (fun d => Wi W (c + d))
  simp_rw [e2]
  calc tint x k (fun c => tint x (ℓ - k) (fun d₁ => tint x 1 (fun d₂ => Wi W (c + (d₁ + d₂))))
        * (1 - ZF ℓ W x h t c))
      = tint x k (fun c => tint x (ℓ - k) (fun d₁ => tint x 1 (fun d₂ => Wi W (c + (d₁ + d₂)))
          * (1 - ZF ℓ W x h t c))) := by
        congr 1; funext c
        unfold tint; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_; ring
    _ ≤ tint x k (fun c => tint x (ℓ - k) (fun d₁ => tint x 1 (fun d₂ => Wi W (c + d₁ + d₂))
          * (1 - ZF ℓ W x h t (c + d₁)))) := by
        refine tint_mono x hx0 fun c _ => tint_mono x hx0 fun d₁ _ => ?_
        simp_rw [add_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (tint_nonneg x hx0 fun _ _ => Wi_nonneg _)
        have := ZF_anti hdiag hx hh ht (c := c) (c' := c + d₁) (fun i => Nat.le_add_right _ _)
        linarith
    _ = tint x (k + (ℓ - k)) (fun c => tint x 1 (fun d => Wi W (c + d))
          * (1 - ZF ℓ W x h t c)) :=
        (tint_add x k (ℓ - k) (fun c => tint x 1 (fun d => Wi W (c + d))
          * (1 - ZF ℓ W x h t c))).symm
    _ = _ := by rw [Nat.add_sub_cancel' hk]

end loss2

end

end Papers.turan_poisson_insertion
