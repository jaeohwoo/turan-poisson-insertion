/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.LightMixed

/-!
# Lemma 4.2: many light edges force two disjoint link edges

Assume `ℓ ≥ 2` and `P*(light) ≥ 3/4`. For `0 < t ≤ s_r`, the paper proves
`D(t) ≥ t^{2ℓ} / (8 (ℓ!)²)`. The proof inserts a root `v` and two groups `a, b` of `ℓ` labels
with the iterated insertion identity (3.2), keeps the event `E` (`Good`), and bounds its failure
by a union bound over sets of marked positions, using the mixed estimate (4.6) (`Psi_le`).

* `expect_Comp_le`: `E[Comp(n, σ)] ≤ z^{r-|σ|} K(σ)`.
* `expect_good_ge`: the insertion step for fixed `(v, a, b)`.
* `two_fact_sq_DF_ge`: `2 (ℓ!)² D ≥ z^{2ℓ} (N0 - ∑_S c_S Ψ'(S))`.
* `union_sum_le`: the numerical bound on the union bound, `≤ (5/16) p²`.
* `lemma_4_2`: the lemma.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {ℓ : ℕ} {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

/-! ### Expected completions -/

/-- `E_z[Comp(n, σ)] ≤ z^{r - |σ|} K(σ)`, and `Comp` vanishes when `|σ| > r`. -/
theorem expect_Comp_le (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i) (hh : 0 < h)
    {t : ℝ} (ht : 0 < t) (σ : X → ℕ) :
    expect (lists ℓ W) x (t / h) (fun n => Comp ℓ W n σ)
      ≤ if len σ ≤ ℓ + 1 then (t / h) ^ (ℓ + 1 - len σ) * Kc ℓ W x σ else 0 := by
  have hZ := partition_lists_pos hdiag hx hh ht
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  unfold Comp
  split_ifs with hσ
  · rw [expect_sum]
    unfold Kc tint
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have e : expect (lists ℓ W) x (t / h)
        (fun n => (descProd n (cnt c) : ℝ) * Wi W (σ + cnt c))
        = (t / h) ^ len (cnt c) * (∏ i, x i ^ cnt c i) * expect (lists ℓ W) x (t / h)
          (fun n => if n + cnt c ∈ lists ℓ W then Wi W (σ + cnt c) else 0) :=
      expect_descProd (lists_down_add hdiag) (t / h) (cnt c) (fun _ => Wi W (σ + cnt c))
    rw [e, len_cnt, prod_pow_cnt]
    have hle : expect (lists ℓ W) x (t / h)
        (fun n => if n + cnt c ∈ lists ℓ W then Wi W (σ + cnt c) else 0) ≤ Wi W (σ + cnt c) := by
      calc _ ≤ expect (lists ℓ W) x (t / h) (fun _ => Wi W (σ + cnt c)) :=
            expect_mono hz hx0 hZ fun n _ => by
              split_ifs
              · exact le_rfl
              · exact Wi_nonneg _
        _ = _ := expect_const _ hZ.ne'
    have hp : 0 ≤ ∏ i, x (c i) := Finset.prod_nonneg fun i _ => hx0 _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hp) (pow_nonneg hz _)
  · exact (expect_const 0 hZ.ne').le

/-- The coefficient `c_S = z^{r-|S|} / (r-|S|)!` of the union bound (zero when `|S| > r`). -/
@[expose] noncomputable def cS (ℓ : ℕ) (z : ℝ) (S : Finset (Mk ℓ)) : ℝ :=
  (if S.card ≤ ℓ + 1 then z ^ (ℓ + 1 - S.card) else 0) / (ℓ + 1 - S.card).factorial

theorem cS_nonneg {z : ℝ} (hz : 0 ≤ z) (S : Finset (Mk ℓ)) : 0 ≤ cS ℓ z S := by
  unfold cS
  split_ifs <;> positivity

theorem expect_Bad_le (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i) (hh : 0 < h)
    {t : ℝ} (ht : 0 < t) (v : X) (a b : Fin ℓ → X) :
    expect (lists ℓ W) x (t / h) (fun n => Bad ℓ W n v a b)
      ≤ ∑ S ∈ Tset ℓ, cS ℓ (t / h) S * Kc ℓ W x (cntS (mk v a b) S) := by
  unfold Bad
  rw [expect_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  have e : expect (lists ℓ W) x (t / h)
      (fun n => Comp ℓ W n (cntS (mk v a b) S) / (ℓ + 1 - S.card).factorial)
      = ((ℓ + 1 - S.card).factorial : ℝ)⁻¹ *
        expect (lists ℓ W) x (t / h) (fun n => Comp ℓ W n (cntS (mk v a b) S)) := by
    rw [← expect_mul_left]
    refine expect_congr fun n _ => ?_
    ring
  rw [e]
  have hc := expect_Comp_le hdiag hx hh ht (cntS (mk v a b) S)
  rw [len_cntS] at hc
  have hf : 0 ≤ ((ℓ + 1 - S.card).factorial : ℝ)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left hc hf).trans (le_of_eq ?_)
  unfold cS
  split_ifs <;> ring

open Classical in
/-- Pointwise: `1(n + a + b feasible, E) ≥ 1 - Bad`. -/
theorem good_ind_ge (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) {n : X → ℕ} (hn : n ∈ lists ℓ W)
    (v : X) (a b : Fin ℓ → X) :
    1 - Bad ℓ W n v a b ≤ if n + (cnt a + cnt b) ∈ lists ℓ W then
      (if Good ℓ W n v a b then (1 : ℝ) else 0) else 0 := by
  by_cases hG : Good ℓ W n v a b
  · have hf := good_feasible hdiag hG
    simp only [hf, hG, ↓reduceIte]
    linarith [Bad_nonneg (W := W) n v a b]
  · have := one_le_bad hdiag hn hG
    simp only [hG, ↓reduceIte, ite_self]
    linarith

theorem prod_pow_cnt_add (a b : Fin ℓ → X) :
    ∏ i, x i ^ (cnt a + cnt b) i = (∏ k, x (a k)) * (∏ k, x (b k)) := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_cnt]

open Classical in
/-- **The insertion step**: for fixed `(v, a, b)`,
`E[(n)_{a+b} 1(E for n - a - b)] ≥ z^{2ℓ} x^a x^b (1 - ∑_S c_S K(S))`. -/
theorem expect_good_ge (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i) (hh : 0 < h)
    {t : ℝ} (ht : 0 < t) (v : X) (a b : Fin ℓ → X) :
    (t / h) ^ (2 * ℓ) * ((∏ k, x (a k)) * (∏ k, x (b k))) *
        (1 - ∑ S ∈ Tset ℓ, cS ℓ (t / h) S * Kc ℓ W x (cntS (mk v a b) S))
      ≤ expect (lists ℓ W) x (t / h) (fun n =>
          if Good ℓ W (n - (cnt a + cnt b)) v a b
            then (descProd n (cnt a + cnt b) : ℝ) else 0) := by
  have hZ := partition_lists_pos hdiag hx hh ht
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set d := cnt a + cnt b with hd
  have e1 : expect (lists ℓ W) x (t / h) (fun n =>
      if Good ℓ W (n - d) v a b then (descProd n d : ℝ) else 0)
      = expect (lists ℓ W) x (t / h) (fun n => (descProd n d : ℝ) *
          (if Good ℓ W (n - d) v a b then (1 : ℝ) else 0)) := by
    refine expect_congr fun n _ => ?_
    by_cases hG : Good ℓ W (n - d) v a b <;> simp [hG]
  rw [e1, expect_descProd (lists_down_add hdiag) (t / h) d
    (fun m => if Good ℓ W m v a b then (1 : ℝ) else 0), prod_pow_cnt_add]
  have hlen : len d = 2 * ℓ := by rw [hd, len_add, len_cnt, len_cnt]; ring
  rw [hlen]
  have hpos : 0 ≤ (t / h) ^ (2 * ℓ) * ((∏ k, x (a k)) * (∏ k, x (b k))) :=
    mul_nonneg (pow_nonneg hz _) (mul_nonneg (Finset.prod_nonneg fun i _ => hx0 _)
      (Finset.prod_nonneg fun i _ => hx0 _))
  refine mul_le_mul_of_nonneg_left ?_ hpos
  have hB := expect_Bad_le hdiag hx hh ht v a b
  have e2 : expect (lists ℓ W) x (t / h) (fun n => 1 - Bad ℓ W n v a b)
      = 1 - expect (lists ℓ W) x (t / h) (fun n => Bad ℓ W n v a b) := by
    have := expect_add (S := lists ℓ W) (x := x) (z := t / h) (fun _ => (1 : ℝ))
      (fun n => (-1) * Bad ℓ W n v a b)
    rw [expect_const _ hZ.ne', expect_mul_left] at this
    rw [show (fun n => 1 - Bad ℓ W n v a b) = fun n => 1 + (-1) * Bad ℓ W n v a b by
      funext n; ring, this]
    ring
  have h3 : expect (lists ℓ W) x (t / h) (fun n => 1 - Bad ℓ W n v a b)
      ≤ expect (lists ℓ W) x (t / h) (fun n => if n + d ∈ lists ℓ W then
          (if Good ℓ W n v a b then (1 : ℝ) else 0) else 0) :=
    expect_mono hz hx0 hZ fun n hn => good_ind_ge hdiag hn v a b
  linarith

/-! ### Summing over the root and the two groups -/

open Classical in
theorem Fl_mul_le (v : X) (a b : Fin ℓ → X) (n : X → ℕ) :
    Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) *
        (if Good ℓ W (n - (cnt a + cnt b)) v a b then (descProd n (cnt a + cnt b) : ℝ) else 0)
      ≤ if W (cnt a + unit v) ∧ W (cnt b + unit v) ∧ Good ℓ W (n - (cnt a + cnt b)) v a b
          then (descProd n (cnt a + cnt b) : ℝ) else 0 := by
  unfold Fl
  by_cases ha : W (cnt a + unit v) ∧ Light ℓ W x h (cnt a + unit v)
  · by_cases hb : W (cnt b + unit v) ∧ Light ℓ W x h (cnt b + unit v)
    · by_cases hG : Good ℓ W (n - (cnt a + cnt b)) v a b
      · simp [ha, hb, hG]
      · simp [ha, hb, hG]
    · simp only [hb, ↓reduceIte, mul_zero, zero_mul]
      split_ifs <;> positivity
  · simp only [ha, ↓reduceIte, zero_mul]
    split_ifs <;> positivity

omit [Fintype X] in
theorem cntS_mk' (v : X) (a b : Fin ℓ → X) (S : Finset (Mk ℓ)) :
    cntS (mk v a b) S
      = (if decide (none ∈ S) then unit v else 0) + cntS a (grpA S) + cntS b (grpB S) := by
  rw [cntS_mk]
  by_cases h0 : none ∈ S <;> simp [h0]

omit [DecidableEq X] in
theorem swap_sum3 {ι : Type*} (T : Finset ι)
    (f : X → (Fin ℓ → X) → (Fin ℓ → X) → ι → ℝ) :
    ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, ∑ S ∈ T, f v a b S
      = ∑ S ∈ T, ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, f v a b S := by
  have inner : ∀ v, ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, ∑ S ∈ T, f v a b S
      = ∑ S ∈ T, ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, f v a b S := fun v => by
    calc ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, ∑ S ∈ T, f v a b S
        = ∑ a : Fin ℓ → X, ∑ S ∈ T, ∑ b : Fin ℓ → X, f v a b S :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp_rw [inner, Finset.mul_sum]
  exact Finset.sum_comm

theorem cS_Psi (z : ℝ) (S : Finset (Mk ℓ)) :
    cS ℓ z S * Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
      = ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, cS ℓ z S *
          ((∏ k, x (a k)) * (∏ k, x (b k)) *
            (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) * Kc ℓ W x (cntS (mk v a b) S))) := by
  unfold Psi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, mul_comm (cS ℓ z S) (x v), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cntS_mk']

theorem psi_sum (z : ℝ) :
    ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
      (∏ k, x (a k)) * (∏ k, x (b k)) * (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b)) *
        (1 - ∑ S ∈ Tset ℓ, cS ℓ z S * Kc ℓ W x (cntS (mk v a b) S))
      = N0 ℓ W x h - ∑ S ∈ Tset ℓ, cS ℓ z S *
          Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S) := by
  simp_rw [cS_Psi]
  rw [← swap_sum3, N0_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

open Classical in
/-- **The counting step of Lemma 4.2**: `2 (ℓ!)² D ≥ z^{2ℓ} (N0 - ∑_S c_S Ψ'(S))`. -/
theorem two_fact_sq_DF_ge (hℓ : 2 ≤ ℓ) (hdiag : ∀ i, W (Pi.single i (ℓ + 1)))
    (hx : ∀ i, 0 < x i) (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    (t / h) ^ (2 * ℓ) * (N0 ℓ W x h - ∑ S ∈ Tset ℓ, cS ℓ (t / h) S *
        Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S))
      ≤ 2 * (ℓ.factorial : ℝ) ^ 2 * DF ℓ W x h t := by
  have hZ := partition_lists_pos hdiag hx hh ht
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set z := t / h with hzdef
  have hF : ∀ v (a b : Fin ℓ → X), 0 ≤ Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) :=
    fun v a b => mul_nonneg (Fl_nonneg _ _) (Fl_nonneg _ _)
  calc z ^ (2 * ℓ) * (N0 ℓ W x h - ∑ S ∈ Tset ℓ, cS ℓ z S *
        Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S))
      = ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
          (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b)) *
          (z ^ (2 * ℓ) * ((∏ k, x (a k)) * (∏ k, x (b k))) *
            (1 - ∑ S ∈ Tset ℓ, cS ℓ z S * Kc ℓ W x (cntS (mk v a b) S))) := by
        rw [← psi_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc, mul_comm (z ^ (2 * ℓ)) (x v), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
          (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b)) *
          expect (lists ℓ W) x z (fun n =>
            if Good ℓ W (n - (cnt a + cnt b)) v a b
              then (descProd n (cnt a + cnt b) : ℝ) else 0) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hx0 v)
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left (expect_good_ge hdiag hx hh ht v a b) (hF v a b)
    _ = expect (lists ℓ W) x z (fun n => ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
          Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) *
            (if Good ℓ W (n - (cnt a + cnt b)) v a b
              then (descProd n (cnt a + cnt b) : ℝ) else 0)) := by
        rw [expect_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [expect_mul_left, expect_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [expect_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [expect_mul_left]
    _ ≤ expect (lists ℓ W) x z (fun n => ∑ v, x v *
          (2 * (ℓ.factorial : ℝ) ^ 2 * (if TwoDisjoint ℓ W n v then 1 else 0))) := by
        refine expect_mono hz hx0 hZ fun n _ => ?_
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hx0 v)
        refine le_trans ?_ (sum_pairs_le hℓ n v)
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Fl_mul_le v a b n
    _ = 2 * (ℓ.factorial : ℝ) ^ 2 * DF ℓ W x h t := by
        unfold DF disj
        rw [← expect_mul_left]
        refine expect_congr fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

/-! ### The union bound -/

/-- The bound for one set of `j` marked positions: `t^ℓ/ℓ!` for `j = 1`, `(4r)^{-j}` for
`j ≥ 2`. -/
@[expose] noncomputable def gU (ℓ : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then t ^ ℓ / ℓ.factorial else if 2 ≤ j then qr ℓ ^ j else 0

theorem gU_nonneg {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ gU ℓ t j := by
  unfold gU
  have := qr_pos (ℓ := ℓ)
  split_ifs <;> positivity

theorem card_sigma (S : Finset (Mk ℓ)) :
    S.card = (if decide (none ∈ S) then 1 else 0) + (grpA S).card + (grpB S).card := by
  rw [card_mk S]; simp

theorem len_sigma (v : X) (a b : Fin ℓ → X) (ρ : Bool) (A B : Finset (Fin ℓ)) :
    len ((if ρ then unit v else 0) + cntS a A + cntS b B)
      = (if ρ then 1 else 0) + A.card + B.card := by
  rw [len_add, len_add, len_ite_unit, len_cntS, len_cntS]

/-- One term of the union bound: `c_S Ψ'(S) ≤ p² g(|S|)`. -/
theorem cS_Psi_le (hℓ : 2 ≤ ℓ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hreg : Regular ℓ W x) (hh : 0 < h) (hhp : h ^ ℓ = pmass ℓ W x) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) {S : Finset (Mk ℓ)} (hS : S ∈ Tset ℓ) :
    cS ℓ (t / h) S * Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
      ≤ pmass ℓ W x ^ 2 * gU ℓ t S.card := by
  classical
  have hS' : S ≠ Pa ℓ ∧ S ≠ Pb ℓ ∧ S ≠ ∅ := by simpa [Tset] using hS
  obtain ⟨hSa, hSb, hS0⟩ := hS'
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  have hp : 0 ≤ pmass ℓ W x := by rw [← hhp]; positivity
  have hc0 := cS_nonneg hz S
  have hq := qr_pos (ℓ := ℓ)
  have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS0)
  rcases Nat.lt_or_ge S.card 2 with h1 | h2
  · -- `|S| = 1`: `K ≡ p`.
    have hS1 : S.card = 1 := by omega
    have hPsi : Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
        ≤ pmass ℓ W x ^ 2 * pmass ℓ W x := by
      refine Psi_le_const hx hsum hreg _ _ _ hp fun v a b => le_of_eq ?_
      rw [Kc_len_one hreg (by rw [len_sigma, ← card_sigma, hS1])]
    calc cS ℓ (t / h) S * Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
        ≤ cS ℓ (t / h) S * (pmass ℓ W x ^ 2 * pmass ℓ W x) :=
          mul_le_mul_of_nonneg_left hPsi hc0
      _ = pmass ℓ W x ^ 2 * gU ℓ t S.card := by
          unfold cS gU
          rw [hS1]
          simp only [show 1 ≤ ℓ + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [← hhp, div_pow]
          field_simp
  · have hg : gU ℓ t S.card = qr ℓ ^ S.card := by
      unfold gU; simp [show S.card ≠ 1 by omega, h2]
    rw [hg]
    by_cases hr : S.card ≤ ℓ + 1
    · have hPsi := Psi_le hℓ hx hsum hreg hh hhp S hSa hSb h2 hr
      have e : cS ℓ (t / h) S = (t / h) ^ (ℓ + 1 - S.card) / (ℓ + 1 - S.card).factorial := by
        unfold cS; simp [hr]
      calc cS ℓ (t / h) S * Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
          ≤ cS ℓ (t / h) S * (pmass ℓ W x ^ 2 * (qr ℓ ^ S.card * h ^ (ℓ + 1 - S.card))) :=
            mul_le_mul_of_nonneg_left hPsi hc0
        _ = pmass ℓ W x ^ 2 * qr ℓ ^ S.card *
              (t ^ (ℓ + 1 - S.card) / (ℓ + 1 - S.card).factorial) := by
            rw [e, div_pow]
            field_simp
        _ ≤ pmass ℓ W x ^ 2 * qr ℓ ^ S.card * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by positivity)]
            calc t ^ (ℓ + 1 - S.card) ≤ 1 := pow_le_one₀ ht.le ht1
              _ ≤ _ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
        _ = _ := by ring
    · have e : cS ℓ (t / h) S = 0 := by unfold cS; simp [hr]
      rw [e, zero_mul]
      positivity

/-- `∑_{2 ≤ j < M + 2} 2^{-j-1} + 2^{-M-2} = 1/4`. -/
theorem geom_tail (M : ℕ) :
    ∑ j ∈ range (M + 2), (if 2 ≤ j then (1 / 2 : ℝ) ^ j / 2 else 0) + (1 / 2) ^ (M + 2)
      = 1 / 4 := by
  induction M with
  | zero => simp [Finset.sum_range_succ]; norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ, show M + 1 + 2 = M + 2 + 1 by ring]
    simp only [show 2 ≤ M + 2 by omega, ↓reduceIte]
    rw [← ih, pow_succ]
    ring

/-- `∑_{j ≥ 2} C(N, j) q^j ≤ 1/4` when `N q ≤ 1/2`. -/
theorem binom_tail_le (N : ℕ) {q : ℝ} (hq : 0 ≤ q) (hNq : N * q ≤ 1 / 2) :
    ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (if 2 ≤ j then q ^ j else 0) ≤ 1 / 4 := by
  have hterm : ∀ j ∈ range (N + 1), (N.choose j : ℝ) * (if 2 ≤ j then q ^ j else 0)
      ≤ if 2 ≤ j then (1 / 2 : ℝ) ^ j / 2 else 0 := by
    intro j _
    split_ifs with hj
    · have hc : (N.choose j : ℝ) ≤ (N : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j N
      have hf : (2 : ℝ) ≤ j.factorial := by
        have := Nat.factorial_le hj
        simp only [Nat.factorial_two] at this
        exact_mod_cast this
      calc (N.choose j : ℝ) * q ^ j ≤ (N : ℝ) ^ j / j.factorial * q ^ j :=
            mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)
        _ = (N * q) ^ j / j.factorial := by rw [mul_pow]; ring
        _ ≤ (1 / 2) ^ j / 2 := by
            have h1 : (N * q) ^ j ≤ (1 / 2 : ℝ) ^ j :=
              pow_le_pow_left₀ (by positivity) hNq j
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) j,
              pow_nonneg (mul_nonneg (Nat.cast_nonneg N) hq) j]
    · simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rcases N with _ | M
  · simp
  · have := geom_tail M
    rw [show M + 1 + 1 = M + 2 by ring]
    have : (0 : ℝ) ≤ (1 / 2) ^ (M + 2) := by positivity
    linarith

theorem card_univ_Mk : (univ : Finset (Mk ℓ)).card = 2 * ℓ + 1 := by
  rw [Finset.card_univ, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; ring

/-- The numerical union bound: `∑_m C(2ℓ+1, m) g(m) ≤ 5/16` for `0 < t ≤ s_r`. -/
theorem sum_gU_le (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : 0 < t) (hts : t ≤ sr ℓ) :
    ∑ m ∈ range (2 * ℓ + 1 + 1), ((2 * ℓ + 1).choose m : ℝ) * gU ℓ t m ≤ 5 / 16 := by
  have hq := qr_pos (ℓ := ℓ)
  have hq4 := qr_le (ℓ := ℓ)
  have hNq : ((2 * ℓ + 1 : ℕ) : ℝ) * qr ℓ ≤ 1 / 2 := by
    unfold qr
    push_cast
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hsplit : ∀ m, ((2 * ℓ + 1).choose m : ℝ) * gU ℓ t m
      = ((2 * ℓ + 1).choose m : ℝ) * (if m = 1 then t ^ ℓ / ℓ.factorial else 0)
        + ((2 * ℓ + 1).choose m : ℝ) * (if 2 ≤ m then qr ℓ ^ m else 0) := by
    intro m
    unfold gU
    rcases Nat.lt_or_ge m 2 with hm | hm
    · by_cases h1 : m = 1 <;> simp [h1, show ¬ 2 ≤ m by omega]
    · simp [show m ≠ 1 by omega, hm]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have h2 := binom_tail_le (2 * ℓ + 1) hq.le hNq
  have h1 : ∑ m ∈ range (2 * ℓ + 1 + 1),
      ((2 * ℓ + 1).choose m : ℝ) * (if m = 1 then t ^ ℓ / ℓ.factorial else 0)
      = (2 * ℓ + 1 : ℕ) * (t ^ ℓ / ℓ.factorial) := by
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (range (2 * ℓ + 1 + 1)) 1]
    simp
  rw [h1]
  have ht1 : t ≤ 1 := hts.trans sr_le_one
  have hτ : t ^ ℓ / ℓ.factorial ≤ qr ℓ ^ 6 := by
    calc t ^ ℓ / ℓ.factorial ≤ t ^ ℓ := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ ℓ.factorial := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
          nlinarith [pow_nonneg ht.le ℓ]
      _ ≤ t := pow_le_of_le_one ht.le ht1 (by omega)
      _ ≤ qr ℓ ^ 6 := hts
  have hq5 : qr ℓ ^ 5 ≤ (1 / 4) ^ 5 := pow_le_pow_left₀ hq.le hq4 5
  have hN0 : (0 : ℝ) ≤ ((2 * ℓ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have : ((2 * ℓ + 1 : ℕ) : ℝ) * (t ^ ℓ / ℓ.factorial) ≤ 1 / 16 := by
    calc ((2 * ℓ + 1 : ℕ) : ℝ) * (t ^ ℓ / ℓ.factorial)
        ≤ ((2 * ℓ + 1 : ℕ) : ℝ) * qr ℓ ^ 6 := mul_le_mul_of_nonneg_left hτ hN0
      _ = (((2 * ℓ + 1 : ℕ) : ℝ) * qr ℓ) * qr ℓ ^ 5 := by ring
      _ ≤ (1 / 2) * (1 / 4) ^ 5 :=
          mul_le_mul hNq hq5 (by positivity) (by norm_num)
      _ ≤ 1 / 16 := by norm_num
  linarith

/-- The union bound: `∑_S c_S Ψ'(S) ≤ (5/16) p²`. -/
theorem union_sum_le (hℓ : 2 ≤ ℓ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hreg : Regular ℓ W x) (hh : 0 < h) (hhp : h ^ ℓ = pmass ℓ W x) {t : ℝ} (ht : 0 < t)
    (hts : t ≤ sr ℓ) :
    ∑ S ∈ Tset ℓ, cS ℓ (t / h) S * Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
      ≤ 5 / 16 * pmass ℓ W x ^ 2 := by
  have ht1 : t ≤ 1 := hts.trans sr_le_one
  have hp : 0 ≤ pmass ℓ W x := by rw [← hhp]; positivity
  calc ∑ S ∈ Tset ℓ, cS ℓ (t / h) S * Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
      ≤ ∑ S ∈ Tset ℓ, pmass ℓ W x ^ 2 * gU ℓ t S.card :=
        Finset.sum_le_sum fun S hS => cS_Psi_le hℓ hx hsum hreg hh hhp ht ht1 hS
    _ ≤ ∑ S ∈ (univ : Finset (Mk ℓ)).powerset, pmass ℓ W x ^ 2 * gU ℓ t S.card := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun S _ _ => ?_
        exact mul_nonneg (by positivity) (gU_nonneg ht.le _)
    _ = pmass ℓ W x ^ 2 *
          ∑ m ∈ range (2 * ℓ + 1 + 1), ((2 * ℓ + 1).choose m : ℝ) * gU ℓ t m := by
        rw [Finset.sum_powerset_apply_card (fun m => pmass ℓ W x ^ 2 * gU ℓ t m),
          card_univ_Mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [nsmul_eq_mul]
        ring
    _ ≤ pmass ℓ W x ^ 2 * (5 / 16) :=
        mul_le_mul_of_nonneg_left (sum_gU_le (by omega) ht hts) (by positivity)
    _ = _ := by ring

/-! ### Lemma 4.2 -/

/-- **Lemma 4.2.** If `ℓ ≥ 2` and light edges have Palm probability at least `3/4`, then
`D(t) ≥ t^{2ℓ} / (8 (ℓ!)²)` for `0 < t ≤ s_r`. -/
theorem lemma_4_2 (hℓ : 2 ≤ ℓ) (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hh : 0 < h) (hreg : Regular ℓ W x) (hhp : h ^ ℓ = pmass ℓ W x)
    (hP : 3 / 4 ≤ Plight ℓ W x h) :
    ∀ t, 0 < t → t ≤ sr ℓ →
      t ^ (2 * ℓ) / (8 * (ℓ.factorial : ℝ) ^ 2) ≤ DF ℓ W x h t := by
  intro t ht hts
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hp : 0 < pmass ℓ W x := by rw [← hhp]; positivity
  have hN : (pmass ℓ W x * Plight ℓ W x h) ^ 2 ≤ N0 ℓ W x h := by
    rcases N0_ge (h := h) hx0 hsum with h1 | h1
    · exact h1
    · exact absurd h1 hp.ne'
  have hN' : 9 / 16 * pmass ℓ W x ^ 2 ≤ N0 ℓ W x h := by
    have : 3 / 4 * pmass ℓ W x ≤ pmass ℓ W x * Plight ℓ W x h := by nlinarith
    nlinarith
  have hU := union_sum_le hℓ hx0 hsum hreg hh hhp ht hts
  have hD := two_fact_sq_DF_ge hℓ hdiag hx hh ht
  have hz : (t / h) ^ (2 * ℓ) * pmass ℓ W x ^ 2 = t ^ (2 * ℓ) := by
    rw [← hhp, div_pow, ← pow_mul, mul_comm ℓ 2]
    field_simp
  have hzpos : 0 ≤ (t / h) ^ (2 * ℓ) := by positivity
  have key : t ^ (2 * ℓ) / 4 ≤ 2 * (ℓ.factorial : ℝ) ^ 2 * DF ℓ W x h t := by
    refine le_trans ?_ hD
    rw [← hz]
    have : pmass ℓ W x ^ 2 / 4 ≤ N0 ℓ W x h - ∑ S ∈ Tset ℓ, cS ℓ (t / h) S *
        Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S) := by linarith
    nlinarith
  have hf : (0 : ℝ) < (ℓ.factorial : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end

end Papers.turan_poisson_insertion
