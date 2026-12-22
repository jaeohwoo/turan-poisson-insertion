/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Lemma32

/-!
# Endpoints of `R` and the integrated inequality (end of Lemma 3.2)

* `bridge`: integrating a symmetric function of `k` independent labels of law `x` equals
  `k! ∑_{len b = k} coef x b · f b` (the multinomial formula). This identifies
  `p = ∫ W dx^{⊗ r}` and the regularity condition `∫ W(a, b) dx^{⊗ ℓ}(b) = p` with their
  count-vector forms.
* `tendsto_RF_zero`: `R(0+) = 1`.
* `tendsto_RF_atTop`: `R(∞) = ℓ! / (A^ℓ p)` with `A` the maximum length of a feasible list.
* `integral_inequality`: equation (3.5).
-/

namespace Papers.turan_poisson_insertion

open Finset Filter Topology MeasureTheory Set

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Lists of a given length -/

/-- The count vectors of length `k`. -/
@[expose] def level (k : ℕ) : Finset (X → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (k + 1)).filter fun n => len n = k

omit [DecidableEq X] in
theorem le_len (n : X → ℕ) (i : X) : n i ≤ len n :=
  Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem mem_level {k : ℕ} {n : X → ℕ} : n ∈ level k ↔ len n = k := by
  unfold level
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  rw [Finset.mem_range]
  have := le_len n i
  omega

theorem sum_ite_len (S : Finset (X → ℕ)) (k : ℕ) (hS : ∀ n, len n = k → n ∈ S)
    (g : (X → ℕ) → ℝ) :
    ∑ n ∈ S, (if len n = k then g n else 0) = ∑ n ∈ level k, g n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  rw [Finset.mem_filter, mem_level]
  exact ⟨fun h => h.2, fun h => ⟨hS n h, h⟩⟩

omit [DecidableEq X] in
theorem len_eq_zero_iff (n : X → ℕ) : len n = 0 ↔ n = 0 := by
  unfold len
  rw [Finset.sum_eq_zero_iff]
  simp [funext_iff]

theorem level_zero : (level 0 : Finset (X → ℕ)) = {0} := by
  ext n
  rw [mem_level, len_eq_zero_iff, Finset.mem_singleton]

omit [DecidableEq X] in
theorem coef_zero (x : X → ℝ) : coef x 0 = 1 := by simp [coef]

omit [DecidableEq X] in
theorem eq_of_le_of_len_eq {b n : X → ℕ} (hle : b ≤ n) (hl : len b = len n) : b = n := by
  unfold len at hl
  funext i
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 hl i (Finset.mem_univ i)

/-! ### The multinomial bridge -/

/-- The count vector of a tuple of labels. -/
@[expose] def cnt {k : ℕ} (y : Fin k → X) : X → ℕ := fun i => ∑ j, if y j = i then 1 else 0

omit [Fintype X] in
theorem cnt_cons {k : ℕ} (a : X) (y : Fin k → X) :
    cnt (Fin.cons a y : Fin (k + 1) → X) = cnt y + unit a := by
  funext i
  simp only [cnt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, unit]
  rcases eq_or_ne a i with rfl | h
  · simp [add_comm]
  · simp [h, Ne.symm h]

/-- `∑_{len b = k} coef b ∑ₐ xₐ f(b + eₐ) = (k + 1) ∑_{len c = k+1} coef c f(c)`. -/
theorem level_step (x : X → ℝ) (k : ℕ) (f : (X → ℕ) → ℝ) :
    ∑ b ∈ level k, coef x b * ∑ a, x a * f (b + unit a)
      = (k + 1) * ∑ c ∈ level (k + 1), coef x c * f c := by
  classical
  set S : Finset (X → ℕ) :=
    (Fintype.piFinset fun _ => Finset.range (k + 2)).filter fun n => len n ≤ k + 1 with hSdef
  have memS : ∀ n, n ∈ S ↔ len n ≤ k + 1 := by
    intro n
    rw [hSdef, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
    rw [Finset.mem_range]
    have := le_len n i
    omega
  have hS : ∀ n i, n + unit i ∈ S → n ∈ S := by
    intro n i h
    rw [memS] at h ⊢
    rw [len_add, len_unit] at h
    omega
  have key : (∑ n ∈ S, wt 1 x n * ∑ i, (n i : ℝ) *
        (if len (n - unit i) = k then f (n - unit i + unit i) else 0))
      = 1 * ∑ n ∈ S, wt 1 x n * ∑ i, x i *
        (if n + unit i ∈ S then (if len n = k then f (n + unit i) else 0) else 0) :=
    insertion_identity S hS 1 x (fun m i => if len m = k then f (m + unit i) else 0)
  have hR : (∑ n ∈ S, wt 1 x n * ∑ i, x i *
        (if n + unit i ∈ S then (if len n = k then f (n + unit i) else 0) else 0))
      = ∑ b ∈ level k, coef x b * ∑ a, x a * f (b + unit a) := by
    rw [← sum_ite_len S k (fun n hn => by rw [memS]; omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [wt_eq, one_pow, one_mul]
    by_cases hk : len n = k
    · have : ∀ i, n + unit i ∈ S := fun i => by rw [memS, len_add, len_unit]; omega
      simp [this, hk]
    · simp [hk]
  have hL : (∑ n ∈ S, wt 1 x n * ∑ i, (n i : ℝ) *
        (if len (n - unit i) = k then f (n - unit i + unit i) else 0))
      = (k + 1) * ∑ c ∈ level (k + 1), coef x c * f c := by
    rw [Finset.mul_sum, ← sum_ite_len S (k + 1) (fun n hn => by rw [memS]; omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [wt_eq, one_pow, one_mul]
    have hterm : ∀ i, (n i : ℝ) *
        (if len (n - unit i) = k then f (n - unit i + unit i) else 0)
        = (n i : ℝ) * (if len n = k + 1 then f n else 0) := by
      intro i
      rcases Nat.eq_zero_or_pos (n i) with h0 | hp
      · simp [h0]
      · have hl := len_sub_unit n i hp
        rw [sub_unit_add_unit n i hp]
        have hiff : len (n - unit i) = k ↔ len n = k + 1 := by omega
        simp only [hiff]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul]
    have hs : (∑ i, (n i : ℝ)) = (len n : ℝ) := by simp [len]
    rw [hs]
    by_cases hk : len n = k + 1
    · simp only [hk]
      push_cast
      ring
    · simp [hk]
  rw [hL, hR, one_mul] at key
  exact key.symm

/-- **The multinomial bridge**: for every function `f` of the count vector,
`∑_{y ∈ X^k} (∏ⱼ x_{yⱼ}) f(cnt y) = k! ∑_{len b = k} coef x b · f b`. -/
theorem bridge (x : X → ℝ) (k : ℕ) (f : (X → ℕ) → ℝ) :
    ∑ y : Fin k → X, (∏ j, x (y j)) * f (cnt y)
      = (k.factorial : ℝ) * ∑ b ∈ level k, coef x b * f b := by
  induction k generalizing f with
  | zero =>
    have hc : ∀ y : Fin 0 → X, cnt y = 0 := fun y => by funext i; simp [cnt]
    simp [hc, level_zero, coef_zero]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (a : X) (y : Fin k → X),
        (∏ j, x ((Fin.consEquiv fun _ => X) (a, y) j)) * f (cnt ((Fin.consEquiv fun _ => X) (a, y)))
          = x a * ((∏ j, x (y j)) * f (cnt y + unit a)) := by
      intro a y
      change (∏ j, x ((Fin.cons a y : Fin (k + 1) → X) j))
          * f (cnt (Fin.cons a y : Fin (k + 1) → X)) = _
      rw [Fin.prod_univ_succ, cnt_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [e, ← Finset.mul_sum]
    have ih' : ∀ a, ∑ y : Fin k → X, (∏ j, x (y j)) * f (cnt y + unit a)
        = (k.factorial : ℝ) * ∑ b ∈ level k, coef x b * f (b + unit a) :=
      fun a => ih fun c => f (c + unit a)
    simp_rw [ih']
    have swap : ∑ a, x a * ((k.factorial : ℝ) * ∑ b ∈ level k, coef x b * f (b + unit a))
        = (k.factorial : ℝ) * ∑ b ∈ level k, coef x b * ∑ a, x a * f (b + unit a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [swap, level_step]
    push_cast [Nat.factorial_succ]
    ring

/-! ### The edge mass `p` and regularity -/

variable (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ)

open Classical in
/-- `p = ∫ W dx^{⊗ r}` with `r = ℓ + 1`. -/
@[expose] noncomputable def pmass : ℝ :=
  ∑ y : Fin (ℓ + 1) → X, (∏ j, x (y j)) * if W (cnt y) then 1 else 0

open Classical in
/-- Regularity (2.2): `∫ W(a, b) dx^{⊗ ℓ}(b) = p` for every label `a`. -/
@[expose] def Regular : Prop :=
  ∀ a, ∑ y : Fin ℓ → X, (∏ j, x (y j)) * (if W (cnt y + unit a) then 1 else 0) = pmass ℓ W x

/-- The maximum length `A` of a feasible list. -/
@[expose] noncomputable def Amax : ℕ := (lists ℓ W).sup len

variable {ℓ W x}

/-! ### `R(0+) = 1` -/

section zero

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1)

include hdiag in
theorem level_sub_lists {k : ℕ} (hk : k ≤ ℓ) (n : X → ℕ) (hn : len n = k) : n ∈ lists ℓ W := by
  rw [mem_lists hdiag]
  intro m hm hlen
  have := len_mono hm
  omega

include hdiag in
theorem fail_iff_W {n : X → ℕ} (hn : len n = ℓ) (a : X) :
    n + unit a ∉ lists ℓ W ↔ W (n + unit a) := by
  constructor
  · intro hf
    obtain ⟨b, hbn, hbl, hW⟩ := fail_has_edge hdiag (level_sub_lists hdiag le_rfl n hn) hf
    rwa [eq_of_le_of_len_eq hbn (hbl.trans hn.symm)] at hW
  · intro hW hmem
    rw [mem_lists hdiag] at hmem
    exact hmem _ le_rfl (by rw [len_add, len_unit, hn]) hW

include hdiag hsum in
theorem one_sub_ins_short {n : X → ℕ} (hn : len n < ℓ) : 1 - ins (lists ℓ W) x n = 0 := by
  classical
  rw [one_sub_ins x hsum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : n + unit a ∈ lists ℓ W :=
    level_sub_lists hdiag (k := len n + 1) (by omega) _ (by rw [len_add, len_unit])
  simp [this]

/-- The rescaled failure numerator `G(z) = ∑ coef · (1 - U) · z^{len - ℓ}`. -/
@[expose] noncomputable def Gz (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ lists ℓ W, coef x n * (1 - ins (lists ℓ W) x n) * z ^ (len n - ℓ)

include hdiag hsum in
theorem num_eq (z : ℝ) :
    ∑ n ∈ lists ℓ W, wt z x n * (1 - ins (lists ℓ W) x n) = z ^ ℓ * Gz ℓ W x z := by
  unfold Gz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [wt_eq]
  by_cases hn : len n < ℓ
  · rw [one_sub_ins_short hdiag hsum hn]; ring
  · have : len n = ℓ + (len n - ℓ) := by omega
    rw [this, pow_add, Nat.add_sub_cancel_left]
    ring

theorem continuous_Gz : Continuous (Gz ℓ W x) := by
  unfold Gz
  fun_prop

include hdiag hsum in
theorem Gz_zero (hreg : Regular ℓ W x) :
    Gz ℓ W x 0 = pmass ℓ W x / ℓ.factorial := by
  classical
  unfold Gz
  have hterm : ∀ n ∈ lists ℓ W, coef x n * (1 - ins (lists ℓ W) x n) * (0 : ℝ) ^ (len n - ℓ)
      = if len n = ℓ then coef x n * (1 - ins (lists ℓ W) x n) else 0 := by
    intro n _
    by_cases h1 : len n < ℓ
    · rw [one_sub_ins_short hdiag hsum h1]; simp
    · by_cases h2 : len n = ℓ
      · simp [h2]
      · have : len n - ℓ ≠ 0 := by omega
        simp [h2, zero_pow this]
  rw [Finset.sum_congr rfl hterm, sum_ite_len _ ℓ (fun n hn => level_sub_lists hdiag le_rfl n hn)]
  have hW : ∀ n ∈ level ℓ, coef x n * (1 - ins (lists ℓ W) x n)
      = ∑ a, x a * (coef x n * if W (n + unit a) then 1 else 0) := by
    intro n hn
    rw [mem_level] at hn
    rw [one_sub_ins x hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := fail_iff_W hdiag hn a
    by_cases hw : W (n + unit a)
    · simp [hw, this.2 hw]; ring
    · have : n + unit a ∈ lists ℓ W := by by_contra h; exact hw (this.1 h)
      simp [hw, this]
  rw [Finset.sum_congr rfl hW, Finset.sum_comm]
  have hreg' : ∀ a, ∑ n ∈ level ℓ, coef x n * (if W (n + unit a) then 1 else 0)
      = pmass ℓ W x / ℓ.factorial := by
    intro a
    have hb := bridge x ℓ fun c => if W (c + unit a) then (1 : ℝ) else 0
    rw [hreg a] at hb
    have hf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  simp_rw [← Finset.mul_sum, hreg', ← Finset.sum_mul, hsum, one_mul]

omit [DecidableEq X] in
theorem partition_zero_eq (S : Finset (X → ℕ)) (h0 : (0 : X → ℕ) ∈ S) : partition S x 0 = 1 := by
  classical
  unfold partition
  have hterm : ∀ n ∈ S, wt 0 x n = if len n = 0 then coef x n else 0 := by
    intro n _
    rw [wt_eq]
    by_cases h : len n = 0
    · simp [h]
    · simp [h, zero_pow h]
  rw [Finset.sum_congr rfl hterm, sum_ite_len S 0 (fun n hn => by
    rw [len_eq_zero_iff] at hn; rwa [hn]), level_zero, Finset.sum_singleton, coef_zero]

include hdiag hsum in
theorem one_sub_wF (h t : ℝ) (hZ : partition (lists ℓ W) x (t / h) ≠ 0) :
    1 - wF ℓ W x h t = (t / h) ^ ℓ * Gz ℓ W x (t / h) / partition (lists ℓ W) x (t / h) := by
  have e : expect (lists ℓ W) x (t / h) (fun n => 1 - ins (lists ℓ W) x n)
      = expect (lists ℓ W) x (t / h) (fun n => 1 * (fun _ => (1 : ℝ)) n
          + (-1) * ins (lists ℓ W) x n + 0 * ins (lists ℓ W) x n) :=
    expect_congr fun n _ => by ring
  rw [expect_comb, expect_const 1 hZ] at e
  unfold wF
  rw [← num_eq hdiag hsum]
  change _ = expect (lists ℓ W) x (t / h) (fun n => 1 - ins (lists ℓ W) x n)
  rw [e]
  ring

include hdiag hℓ hx hsum in
/-- **`R(0+) = 1`**, for `h^ℓ = p`. -/
theorem tendsto_RF_zero (hreg : Regular ℓ W x) {h : ℝ} (hh : 0 < h)
    (hhp : h ^ ℓ = pmass ℓ W x) :
    Tendsto (fun t => RF ℓ W x h t) (𝓝[>] 0) (𝓝 1) := by
  set Z := fun z => partition (lists ℓ W) x z with hZdef
  have hZc : Continuous Z := continuous_partition _ x
  have hZ0 : Z 0 = 1 := partition_zero_eq _ (zero_mem_lists hdiag)
  have hG0 := Gz_zero hdiag hsum hreg
  have hGc : Continuous (Gz ℓ W x) := continuous_Gz
  set Ψ : ℝ → ℝ := fun z => (ℓ.factorial : ℝ) * Gz ℓ W x z /
    (h ^ ℓ * Z z * (1 - z ^ ℓ * Gz ℓ W x z / Z z) ^ ℓ) with hΨ
  have hpos : (0 : ℝ) < h ^ ℓ := pow_pos hh ℓ
  have hℓ0 : ℓ ≠ 0 := by omega
  have hΨ0 : Ψ 0 = 1 := by
    simp only [hΨ, hZ0, hG0, zero_pow hℓ0, zero_mul, zero_div, sub_zero, one_pow, mul_one]
    rw [← hhp]
    field_simp
  have hcont : ContinuousAt Ψ 0 := by
    have hden : h ^ ℓ * Z 0 * (1 - (0 : ℝ) ^ ℓ * Gz ℓ W x 0 / Z 0) ^ ℓ ≠ 0 := by
      rw [hZ0, zero_pow hℓ0]; simp [hh.ne']
    refine ContinuousAt.div (by fun_prop) ?_ hden
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.pow ?_ ℓ)
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) hZc.continuousAt ?_)
    rw [hZ0]; norm_num
  have hlim : Tendsto (fun t : ℝ => t / h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t / h) (𝓝 0) (𝓝 (0 / h)) :=
      (continuous_id.div_const h).tendsto 0
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hT := (hΨ0 ▸ hcont.tendsto).comp hlim
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hZt : 0 < Z (t / h) := partition_lists_pos hdiag hx hh ht
  have hq : 1 - wF ℓ W x h t = (t / h) ^ ℓ * Gz ℓ W x (t / h) / Z (t / h) :=
    one_sub_wF hdiag hsum h t hZt.ne'
  have hw : wF ℓ W x h t = 1 - (t / h) ^ ℓ * Gz ℓ W x (t / h) / Z (t / h) := by
    simp only [hZdef]; linarith
  have hwpos := wF_pos hdiag hℓ hx hsum hh ht
  rw [hw] at hwpos
  change (ℓ.factorial : ℝ) * Gz ℓ W x (t / h) / (h ^ ℓ * Z (t / h) *
      (1 - (t / h) ^ ℓ * Gz ℓ W x (t / h) / Z (t / h)) ^ ℓ)
    = (ℓ.factorial : ℝ) * (1 - wF ℓ W x h t) / (t ^ ℓ * wF ℓ W x h t ^ ℓ)
  rw [hq, hw]
  generalize hA : 1 - (t / h) ^ ℓ * Gz ℓ W x (t / h) / Z (t / h) = A at hwpos ⊢
  have hA0 : A ≠ 0 := hwpos.ne'
  have hZ0' : Z (t / h) ≠ 0 := hZt.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hh0 : h ≠ 0 := hh.ne'
  field_simp
  rw [div_pow]
  field_simp

end zero

/-! ### `R(∞) = ℓ! / (A^ℓ p)` -/

section infinity

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1)

/-- `P(s) = ∑ coef · s^{A - len}`. -/
@[expose] noncomputable def Ps (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (s : ℝ) : ℝ :=
  ∑ n ∈ lists ℓ W, coef x n * s ^ (Amax ℓ W - len n)

/-- `Q(s) = ∑ coef · len · s^{A - len}`. -/
@[expose] noncomputable def Qs (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (s : ℝ) : ℝ :=
  ∑ n ∈ lists ℓ W, coef x n * lenR n * s ^ (Amax ℓ W - len n)

theorem len_le_Amax {n : X → ℕ} (hn : n ∈ lists ℓ W) : len n ≤ Amax ℓ W :=
  Finset.le_sup (f := len) hn

theorem pow_len_eq {z : ℝ} (hz : z ≠ 0) {n : X → ℕ} (hn : n ∈ lists ℓ W) :
    z ^ len n = z ^ Amax ℓ W * z⁻¹ ^ (Amax ℓ W - len n) := by
  have hle := len_le_Amax hn
  rw [inv_pow, ← pow_sub₀ z hz (Nat.sub_le _ _), Nat.sub_sub_self hle]

theorem expect_len_eq_QP {z : ℝ} (hz : z ≠ 0) (hZ : partition (lists ℓ W) x z ≠ 0) :
    expect (lists ℓ W) x z lenR = Qs ℓ W x z⁻¹ / Ps ℓ W x z⁻¹ := by
  have hnum : ∑ n ∈ lists ℓ W, wt z x n * lenR n = z ^ Amax ℓ W * Qs ℓ W x z⁻¹ := by
    unfold Qs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [wt_eq, pow_len_eq hz hn]
    ring
  have hden : partition (lists ℓ W) x z = z ^ Amax ℓ W * Ps ℓ W x z⁻¹ := by
    unfold partition Ps
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [wt_eq, pow_len_eq hz hn]
    ring
  unfold expect
  rw [hnum, hden]
  have hzA : z ^ Amax ℓ W ≠ 0 := pow_ne_zero _ hz
  rw [hden] at hZ
  have hP : Ps ℓ W x z⁻¹ ≠ 0 := right_ne_zero_of_mul hZ
  field_simp

omit [DecidableEq X] in
theorem coef_pos (hx : ∀ i, 0 < x i) (n : X → ℕ) : 0 < coef x n := by
  unfold coef
  exact Finset.prod_pos fun j _ => div_pos (pow_pos (hx j) _) (by positivity)

include hdiag hx in
theorem Ps_zero_pos : 0 < Ps ℓ W x 0 := by
  unfold Ps
  obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup (lists ℓ W) ⟨0, zero_mem_lists hdiag⟩ len
  have hterm : ∀ m ∈ lists ℓ W, 0 ≤ coef x m * (0 : ℝ) ^ (Amax ℓ W - len m) := fun m _ =>
    mul_nonneg (coef_pos hx m).le (pow_nonneg le_rfl _)
  have := Finset.single_le_sum hterm hn
  have he : Amax ℓ W - len n = 0 := by unfold Amax; omega
  rw [he, pow_zero, mul_one] at this
  linarith [coef_pos hx n]

theorem Qs_zero : Qs ℓ W x 0 = Amax ℓ W * Ps ℓ W x 0 := by
  unfold Qs Ps
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hle := len_le_Amax hn
  by_cases h : len n = Amax ℓ W
  · simp [h, lenR]; ring
  · have : Amax ℓ W - len n ≠ 0 := by omega
    simp [zero_pow this]

include hdiag hℓ hsum in
theorem Amax_pos : 0 < Amax ℓ W := by
  obtain ⟨i⟩ : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hsum
  have := len_le_Amax (unit_mem_lists hdiag hℓ i)
  rw [len_unit] at this
  omega

include hdiag hℓ hx hsum in
/-- **`R(∞) = ℓ! / (A^ℓ p)`**, for `h^ℓ = p`. -/
theorem tendsto_RF_atTop {h : ℝ} (hh : 0 < h) (hhp : h ^ ℓ = pmass ℓ W x) :
    Tendsto (fun t => RF ℓ W x h t) atTop
      (𝓝 ((ℓ.factorial : ℝ) / ((Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x))) := by
  set P := Ps ℓ W x with hPdef
  set Q := Qs ℓ W x with hQdef
  have hPc : Continuous P := by rw [hPdef]; unfold Ps; fun_prop
  have hQc : Continuous Q := by rw [hQdef]; unfold Qs; fun_prop
  have hP0 : 0 < P 0 := Ps_zero_pos hdiag hx
  have hQ0 : Q 0 = Amax ℓ W * P 0 := Qs_zero
  have hA : (0 : ℝ) < Amax ℓ W := by exact_mod_cast Amax_pos hdiag hℓ hsum
  have hr0 : Q 0 / P 0 = Amax ℓ W := by rw [hQ0]; field_simp
  set Φ : ℝ → ℝ := fun s => (ℓ.factorial : ℝ) * (1 - s * (Q s / P s)) / (h * (Q s / P s)) ^ ℓ
    with hΦ
  have hΦ0 : Φ 0 = (ℓ.factorial : ℝ) / ((Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x) := by
    simp only [hΦ, hr0, zero_mul, sub_zero, mul_one]
    rw [← hhp, mul_pow, mul_comm]
  have hcont : ContinuousAt Φ 0 := by
    have hden : (h * (Q 0 / P 0)) ^ ℓ ≠ 0 := by
      rw [hr0]; exact pow_ne_zero _ (mul_pos hh hA).ne'
    have hq : ContinuousAt (fun s => Q s / P s) 0 :=
      hQc.continuousAt.div hPc.continuousAt hP0.ne'
    refine ContinuousAt.div ?_ ((continuousAt_const.mul hq).pow ℓ) hden
    exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.mul hq))
  have hlim : Tendsto (fun t : ℝ => (t / h)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_div_const hh)
  have hT := (hΦ0 ▸ hcont.tendsto).comp hlim
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hz : t / h ≠ 0 := (div_pos ht hh).ne'
  have hZ := partition_lists_pos hdiag hx hh ht
  have hEN := expect_len (x := x) (lists_down hdiag) (t / h)
  rw [expect_len_eq_QP hz hZ.ne'] at hEN
  have hw : wF ℓ W x h t = (t / h)⁻¹ * (Q (t / h)⁻¹ / P (t / h)⁻¹) := by
    unfold wF
    rw [hEN]
    field_simp
  change Φ (t / h)⁻¹ = (ℓ.factorial : ℝ) * (1 - wF ℓ W x h t) / (t ^ ℓ * wF ℓ W x h t ^ ℓ)
  rw [hw, ← mul_pow]
  have htw : t * ((t / h)⁻¹ * (Q (t / h)⁻¹ / P (t / h)⁻¹)) = h * (Q (t / h)⁻¹ / P (t / h)⁻¹) := by
    field_simp
  rw [htw]

end infinity

/-! ### The integrated inequality (3.5) -/

section integral

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hℓ : 1 ≤ ℓ) (hx : ∀ i, 0 < x i)
  (hsum : ∑ i, x i = 1) {h : ℝ} (hh : 0 < h)

include hdiag hx hh in
theorem continuousAt_DF {t : ℝ} (ht : 0 < t) : ContinuousAt (fun s => DF ℓ W x h s) t := by
  have hz : t / h ≠ 0 := (div_pos ht hh).ne'
  exact ((hasDerivAt_expect (lists ℓ W) x (disj (ℓ := ℓ) (W := W) x) hz
    (partition_lists_pos hdiag hx hh ht).ne').comp t ((hasDerivAt_id t).div_const h)).continuousAt

include hdiag hℓ hx hsum hh in
/-- **Equation (3.5)**: for every `s > 0`,
`1 - ℓ!/(A^ℓ p) ≥ 1 - R(s) + ℓ! ℓ ∫_s^∞ D(t) t^{-ℓ-1} dt`. -/
theorem integral_inequality (hhp : h ^ ℓ = pmass ℓ W x) {s : ℝ} (hs : 0 < s) :
    1 - RF ℓ W x h s + (ℓ.factorial : ℝ) * ℓ * ∫ t in Ioi s, DF ℓ W x h t * (t ^ (ℓ + 1))⁻¹
      ≤ 1 - (ℓ.factorial : ℝ) / ((Amax ℓ W : ℝ) ^ ℓ * pmass ℓ W x) := by
  set R' : ℝ → ℝ := fun t => deriv (fun u => RF ℓ W x h u) t with hR'
  have hR : ∀ t ∈ Ici s, HasDerivAt (fun u => RF ℓ W x h u) (R' t) t := by
    intro t ht
    obtain ⟨R0, hR0, -, -⟩ := lemma_3_2 hdiag hℓ hx hsum hh (lt_of_lt_of_le hs ht)
    simp only [hR', hR0.deriv]
    exact hR0
  have hbound : ∀ t ∈ Ioi s,
      (ℓ.factorial : ℝ) * ℓ * DF ℓ W x h t / t ^ ℓ ≤ -t * R' t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hs ht
    obtain ⟨R0, hR0, -, hb⟩ := lemma_3_2 hdiag hℓ hx hsum hh ht0
    simp only [hR', hR0.deriv]
    exact hb
  have hD0 : ∀ t ∈ Ioi s, 0 ≤ DF ℓ W x h t := fun t ht =>
    (delta_ge_D hdiag hx hsum hh (lt_trans hs ht)).2
  have hneg : ∀ t ∈ Ioi s, R' t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := lt_trans hs ht
    have h1 := hbound t ht
    have h2 : 0 ≤ (ℓ.factorial : ℝ) * ℓ * DF ℓ W x h t / t ^ ℓ := by
      have := hD0 t ht
      positivity
    nlinarith
  have hlim := tendsto_RF_atTop hdiag hℓ hx hsum hh hhp
  have hint := integral_Ioi_of_hasDerivAt_of_nonpos' hR hneg hlim
  have hRint := integrableOn_Ioi_deriv_of_nonpos' hR hneg hlim
  set f : ℝ → ℝ := fun t => (ℓ.factorial : ℝ) * ℓ * (DF ℓ W x h t * (t ^ (ℓ + 1))⁻¹) with hf
  have hfle : ∀ t ∈ Ioi s, f t ≤ -R' t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hs ht
    have h1 := hbound t ht
    have e : f t = (ℓ.factorial : ℝ) * ℓ * DF ℓ W x h t / t ^ ℓ / t := by
      simp only [hf]; field_simp; ring
    rw [e, div_le_iff₀ ht0]
    linarith
  have hf0 : ∀ t ∈ Ioi s, 0 ≤ f t := by
    intro t ht
    have := hD0 t ht
    have ht0 : 0 < t := lt_trans hs ht
    simp only [hf]
    positivity
  have hfc : ContinuousOn f (Ioi s) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hs ht
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.mul ((continuousAt_DF hdiag hx hh ht0).mul ?_)
    exact (continuousAt_id.pow _).inv₀ (pow_ne_zero _ ht0.ne')
  have hfint : IntegrableOn f (Ioi s) := by
    refine Integrable.mono' hRint.neg (hfc.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (hf0 t ht)]
    exact hfle t ht
  have hmono : ∫ t in Ioi s, f t ≤ ∫ t in Ioi s, -R' t :=
    setIntegral_mono_on hfint hRint.neg measurableSet_Ioi hfle
  rw [integral_neg, hint] at hmono
  have hconst : ∫ t in Ioi s, f t
      = (ℓ.factorial : ℝ) * ℓ * ∫ t in Ioi s, DF ℓ W x h t * (t ^ (ℓ + 1))⁻¹ := by
    simp only [hf]
    exact integral_const_mul _ _
  rw [hconst] at hmono
  linarith

end integral

end

end Papers.turan_poisson_insertion
