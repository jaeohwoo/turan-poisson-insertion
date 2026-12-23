/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S6Bridge
public import Papers.turan_poisson_insertion.S6Norm
public import Papers.turan_poisson_insertion.S6Resid

/-!
# Corollary 6.2: trading repairs against the residual

For a regular triple pattern (`ℓ = 2`), `h² = p`, `0 < τ ≤ 1`, `t_η ≤ 1`, `t > 0`, `η ≥ 0` with
`12 τ η ≤ 1`, and `f = min(k, τ)`, we prove (`trade`)

`Δ + z V_res ≥ 2 (1 - 8τη) D(t) + 2η t² e^{-3t²/2} E*[(Y + tH) e^{-tσ}] / 3`
`              - 2η² t [(1 + 7t²/2) λ + 2t Q₂ + t³ - Θ_t]`.

The inputs from §5 are two hypotheses:

* (5.1), `Z_{ab} ≤ exp(-t e^{-t²/2} k(a,b))`, used through `norm_bound`;
* the lower bound for the probability of the event `Ev a b r` of the paragraph "The term `F'`"
  (`e^{-3t²/2 - tσ} (1 + t(k(a,r) + k(b,r)))`), which the paper derives from Lemma 5.1,
  Lemma 5.2 and Harris's inequality.

The combinatorial facts used in that paragraph (the event implies joint insertability and at most
three incident positions, `Ev_good`) are proved here.
-/

namespace Papers.turan_poisson_insertion

namespace S6

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ}

/-! ### `E d' = Δ` -/

theorem sum_dcnt (hsum : ∑ i, x i = 1) (n : X → ℕ) :
    ∑ r, x r * dcnt W n r = 2 * (1 - ins (lists 2 W) x n) - pdel (lists 2 W) x n := by
  unfold dcnt pdel
  rw [one_sub_ins x hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem expect_dcnt (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    expect (lists 2 W) x (t / h) (fun n => ∑ r, x r * dcnt W n r) = ΔF 2 W x h t := by
  have hZ := partition_lists_pos hdiag hx hh ht
  rw [expect_congr fun n _ => sum_dcnt hsum n, expect_sub',
    expect_mul_left, expect_sub', expect_const _ hZ.ne']
  unfold ΔF wF PF
  push_cast
  ring

/-! ### `E P' = E[S U]` -/

theorem ins_eq_Ur (m : X → ℕ) : ins (lists 2 W) x m = ∑ r, x r * Ur W r m := rfl

theorem sum_Pcnt (f : X → X → ℝ) (n : X → ℕ) :
    ∑ r, x r * Pcnt W f n r = ∑ a, ∑ b, (descProd n (unit a + unit b) : ℝ) *
      (f a b * (ins (lists 2 W) x n - ins (lists 2 W) x (n - unit a)
        - ins (lists 2 W) x (n - unit b) + ins (lists 2 W) x (n - unit a - unit b))) := by
  unfold Pcnt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [ins_eq_Ur]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- `E P' = E[S U]`: identity (6.1) for `F = U`, read backwards. -/
theorem expect_Pcnt (hdiag : ∀ i, W (Pi.single i (2 + 1))) {f : X → X → ℝ}
    (hf : ∀ a b, f a b = f b a) (z : ℝ) :
    expect (lists 2 W) x z (fun n => ∑ r, x r * Pcnt W f n r)
      = expect (lists 2 W) x z (fun n => Sstat (lists 2 W) x z f n * ins (lists 2 W) x n) := by
  have hS := lists_down_add (W := W) hdiag
  rw [adjoint_identity (x := x) (z := z) hS hf, expect_congr fun n _ => sum_Pcnt f n,
    expect_sum2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  set U := ins (lists 2 W) x
  have e : (fun n => (descProd n (unit a + unit b) : ℝ) * (f a b * (U n - U (n - unit a)
        - U (n - unit b) + U (n - unit a - unit b))))
      = fun n => f a b * ((descProd n (unit a + unit b) : ℝ) * (U n - U (n - unit a)
        - U (n - unit b) + U (n - unit a - unit b))) := by
    funext n; ring
  rw [e, expect_mul_left, expect_pair hS]
  have e2 : expect (lists 2 W) x z (fun n => if n + unit a + unit b ∈ lists 2 W then
        U (n + unit a + unit b) - U (n + unit a + unit b - unit a)
          - U (n + unit a + unit b - unit b) + U (n + unit a + unit b - unit a - unit b)
        else 0) = expect (lists 2 W) x z (d2 (lists 2 W) U a b) := by
    refine expect_congr fun n _ => ?_
    unfold d2
    have h1 : n + unit a + unit b - unit a = n + unit b := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; omega
    have h2 : n + unit a + unit b - unit b = n + unit a := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; omega
    have h3 : n + unit a + unit b - unit a - unit b = n := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; omega
    rw [h3, h1, h2]
    split_ifs <;> ring
  rw [e2]
  ring

/-! ### The event of the paragraph "The term `F'`" -/

open Classical in
/-- Labels in the completion sets of `ar` or `br` but not in that of `ab`. -/
@[expose] noncomputable def Jset (W : (X → ℕ) → Prop) (a b r : X) : Finset X :=
  univ.filter fun y => (W (tri a r y) ∨ W (tri b r y)) ∧ ¬ W (tri a b y)

/-- The event: no two positions complete `a`, `b` or `r`; no position completes `ab`; at most one
position has a label in the completion sets of `ar` or `br` outside that of `ab`. -/
@[expose] def Ev (W : (X → ℕ) → Prop) (a b r : X) (n : X → ℕ) : Prop :=
  (∀ c, (c = a ∨ c = b ∨ c = r) → ∀ m, m ≤ n → len m = 2 → ¬ W (m + unit c)) ∧
  (∀ y, 0 < n y → ¬ W (tri a b y)) ∧ ∑ y ∈ Jset W a b r, n y ≤ 1

omit [Fintype X] in
theorem unit_apply_ne {c i : X} (h : c ≠ i) : unit c i = 0 := by
  simp [unit, Ne.symm h]

omit [Fintype X] in
/-- If two positions of `n + a + b` are not two old positions, one of them is `a` or `b`. -/
theorem pair_old_or_new {n : X → ℕ} {a b c d : X} (h : unit c + unit d ≤ n + unit a + unit b)
    (hn : ¬ unit c + unit d ≤ n) : c = a ∨ c = b ∨ d = a ∨ d = b := by
  by_contra hne
  push Not at hne
  obtain ⟨hca, hcb, hda, hdb⟩ := hne
  apply hn
  intro i
  have hi := h i
  simp only [Pi.add_apply] at hi ⊢
  by_cases hia : i = a
  · rw [hia, unit_apply_ne hca, unit_apply_ne hda]; omega
  · by_cases hib : i = b
    · rw [hib, unit_apply_ne hcb, unit_apply_ne hdb]; omega
    · rw [unit_apply_ne (Ne.symm hia), unit_apply_ne (Ne.symm hib)] at hi
      omega

/-- The event implies that `a, b` are jointly insertable and that at most three positions of
`n + a + b` are incident to link edges of `r`. -/
theorem Ev_good (hdiag : ∀ i, W (Pi.single i (2 + 1))) {a b r : X} (hab : W (tri a b r))
    {n : X → ℕ} (hn : n ∈ lists 2 W) (hE : Ev W a b r n) :
    n + unit a + unit b ∈ lists 2 W ∧ incCnt W (n + unit a + unit b) r ≤ 3 := by
  classical
  obtain ⟨E1, E2, E3⟩ := hE
  have h1 : n + unit a ∈ lists 2 W := by
    by_contra hc
    obtain ⟨e₁, e₂, hle, hW⟩ := core hdiag hn hc
    exact E1 a (Or.inl rfl) _ hle (len_unit2 _ _) hW
  have h2 : n + unit a + unit b ∈ lists 2 W := by
    by_contra hc
    obtain ⟨e₁, e₂, hle, hW⟩ := core hdiag h1 hc
    by_cases hsub : unit e₁ + unit e₂ ≤ n
    · exact E1 b (Or.inr (Or.inl rfl)) _ hsub (len_unit2 _ _) hW
    · obtain ⟨hpos, hle'⟩ := peel hle hsub
      have hea : e₁ = a ∨ e₂ = a := by
        by_contra hne
        push Not at hne
        simp only [Pi.add_apply, unit_apply_ne hne.1, unit_apply_ne hne.2] at hpos
        omega
      rcases hea with he | he
      · rw [he] at hW hle'
        have hu := hle' e₂
        have h11 : unit e₂ e₂ = 1 := by simp [unit]
        simp only [Pi.add_apply, Pi.sub_apply] at hu
        exact E2 e₂ (by omega) (by rw [tri_swap23]; exact hW)
      · rw [he] at hW hle'
        have hu := hle' e₁
        have h11 : unit e₁ e₁ = 1 := by simp [unit]
        simp only [Pi.add_apply, Pi.sub_apply] at hu
        exact E2 e₁ (by omega) (by rw [tri_swap23, tri_swap12]; exact hW)
  refine ⟨h2, ?_⟩
  have hkey : ∀ c, 0 < n c → (∃ d, unit c + unit d ≤ n + unit a + unit b ∧ W (tri c d r)) →
      (W (tri a r c) ∨ W (tri b r c)) ∧ ¬ W (tri a b c) := by
    rintro c hc ⟨d, hle, hW⟩
    refine ⟨?_, E2 c hc⟩
    by_cases hsub : unit c + unit d ≤ n
    · exact absurd hW (E1 r (Or.inr (Or.inr rfl)) _ hsub (len_unit2 _ _))
    · rcases pair_old_or_new hle hsub with h | h | h | h
      · right; rw [h, tri_swap23, tri_swap12]; exact hab
      · left; rw [h, tri_swap23]; exact hab
      · left; rw [← h, tri_swap23, tri_swap12]; exact hW
      · right; rw [← h, tri_swap23, tri_swap12]; exact hW
  unfold incCnt
  refine le_trans (Finset.sum_le_sum (g := fun c => (if (W (tri a r c) ∨ W (tri b r c)) ∧
      ¬ W (tri a b c) then n c else 0) + unit a c + unit b c) fun c _ => ?_) ?_
  · simp only [Pi.add_apply]
    by_cases hI : ∃ d, unit c + unit d ≤ n + unit a + unit b ∧ W (tri c d r)
    · simp only [hI, ↓reduceIte, mul_one]
      rcases Nat.eq_zero_or_pos (n c) with h0 | hp
      · rw [h0]; omega
      · have hk := hkey c hp hI
        simp only [hk, not_false_eq_true, and_self, ↓reduceIte, le_refl]
    · simp only [hI, ↓reduceIte, mul_zero]; omega
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
    have ha : ∑ c, unit a c = 1 := len_unit a
    have hb : ∑ c, unit b c = 1 := len_unit b
    have hJ : ∑ c ∈ univ.filter (fun y => (W (tri a r y) ∨ W (tri b r y)) ∧ ¬ W (tri a b y)),
        n c ≤ 1 := E3
    omega

/-! ### The lower bound for `E F'` -/

theorem Fcnt_eq (f : X → X → ℝ) (n : X → ℕ) (r : X) :
    Fcnt W f n r = ∑ a, ∑ b, (descProd n (unit a + unit b) : ℝ) *
      (if incCnt W n r ≤ 3 then f a b * Wt W a b r else 0) := by
  classical
  unfold Fcnt
  by_cases hI : incCnt W n r ≤ 3
  · simp only [hI, ↓reduceIte]
  · simp [hI]

/-- The symmetrization: `E*[f_{ab} (1 + t(k_{ac} + k_{bc})) e^{-tσ}] = E*[(Y + tH) e^{-tσ}] / 3`. -/
theorem palm_F_sym {h τ : ℝ} (t : ℝ) :
    palm W x (fun a b c => ff W x h τ a b * (1 + t * (kk W x h a c + kk W x h b c))
        * Real.exp (-(t * sig W x h a b c)))
      = palm W x (fun a b c => (Ysum W x h τ a b c + t * Hsum W x h τ a b c)
          * Real.exp (-(t * sig W x h a b c))) / 3 := by
  set g : X → X → X → ℝ := fun a b c => ff W x h τ a b * (1 + t * (kk W x h a c + kk W x h b c))
    * Real.exp (-(t * sig W x h a b c)) with hg
  have e : ∀ a b c, (Ysum W x h τ a b c + t * Hsum W x h τ a b c)
      * Real.exp (-(t * sig W x h a b c)) = g a b c + g a c b + g c b a := by
    intro a b c
    have s1 : sig W x h a c b = sig W x h a b c := by unfold sig; rw [kk_symm c b]; ring
    have s2 : sig W x h c b a = sig W x h a b c := by
      unfold sig; rw [kk_symm c b, kk_symm c a, kk_symm b a]; ring
    simp only [hg, s1, s2]
    set E := Real.exp (-(t * sig W x h a b c))
    unfold Ysum Hsum sig
    rw [ff_symm c b, kk_symm c b, kk_symm c a, kk_symm b a]
    ring
  rw [palm_congr e, palm_add, palm_add, ← palm_swap23 g, ← palm_swap13 g]
  ring

/-- **The term `F'`**: `E F' ≥ t² e^{-3t²/2} E*[(Y + tH) e^{-tσ}] / 3`, given the lower bound
`hEv` for the probability of the event `Ev`. -/
theorem expect_Fcnt_ge (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    {h τ t : ℝ} (hh : 0 < h) (hp : h ^ 2 = pmass 2 W x) (hτ : 0 ≤ τ) (ht : 0 < t)
    (hEv : ∀ a b r, W (tri a b r) →
      Real.exp (-(3 * t ^ 2 / 2) - t * sig W x h a b r) * (1 + t * (kk W x h a r + kk W x h b r))
        ≤ expect (lists 2 W) x (t / h) (fun n => ind (Ev W a b r n))) :
    t ^ 2 * Real.exp (-(3 * t ^ 2 / 2)) * palm W x (fun a b c =>
        (Ysum W x h τ a b c + t * Hsum W x h τ a b c) * Real.exp (-(t * sig W x h a b c))) / 3
      ≤ expect (lists 2 W) x (t / h) (fun n => ∑ r, x r * Fcnt W (ff W x h τ) n r) := by
  classical
  set z := t / h with hzdef
  set L := lists 2 W
  set f := ff W x h τ with hfdef
  have hS := lists_down_add (W := W) hdiag
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hz : 0 ≤ z := (div_pos ht hh).le
  have hZ := partition_lists_pos hdiag hx hh ht
  have hf0 : ∀ a b, 0 ≤ f a b := ff_nonneg hx0 hh hτ
  set B : X → X → X → ℝ := fun a b r => Real.exp (-(3 * t ^ 2 / 2) - t * sig W x h a b r)
    * (1 + t * (kk W x h a r + kk W x h b r)) with hB
  -- the expectation of `∑_r x_r F'`
  set A : X → X → X → ℝ := fun a b r => expect L x z (fun n =>
    if n + unit a + unit b ∈ L then
      (if incCnt W (n + unit a + unit b) r ≤ 3 then f a b * Wt W a b r else 0) else 0) with hA
  have hEF : expect L x z (fun n => ∑ r, x r * Fcnt W f n r)
      = ∑ r, x r * ∑ a, ∑ b, z ^ 2 * (x a * x b) * A a b r := by
    rw [expect_congr fun n _ => by rw [Finset.sum_congr rfl fun r _ => by rw [Fcnt_eq]],
      expect_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [expect_mul_left, expect_sum2]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [expect_pair hS (fun n => if incCnt W n r ≤ 3 then f a b * Wt W a b r else 0)]
  -- each term
  have hAge : ∀ a b r, f a b * Wt W a b r * B a b r ≤ A a b r := by
    intro a b r
    by_cases hW : W (tri a b r)
    · rw [Wt_eq_one hW, mul_one]
      have hle : expect L x z (fun n => f a b * ind (Ev W a b r n)) ≤ A a b r := by
        refine expect_mono hz hx0 hZ fun n hn => ?_
        by_cases hE : Ev W a b r n
        · obtain ⟨hm, hi⟩ := Ev_good hdiag hW hn hE
          have hm' : n + unit a + unit b ∈ L := hm
          simp only [ind_of hE, hm', hi, ↓reduceIte, Wt_eq_one hW, mul_one, le_refl]
        · rw [ind_of_not hE, mul_zero]
          split_ifs <;> first | exact le_refl _ | exact mul_nonneg (hf0 a b) (Wt_nonneg a b r)
      rw [expect_mul_left] at hle
      exact le_trans (mul_le_mul_of_nonneg_left (hEv a b r hW) (hf0 a b)) hle
    · have h0 : Wt W a b r = 0 := by unfold Wt Wi; simp [hW]
      rw [h0, mul_zero, zero_mul]
      refine expect_nonneg hz hx0 hZ fun n _ => ?_
      split_ifs <;> first | exact le_refl _ | exact mul_nonneg (hf0 a b) (Wt_nonneg a b r)
  have hmono : ∑ r, x r * ∑ a, ∑ b, z ^ 2 * (x a * x b) * (f a b * Wt W a b r * B a b r)
      ≤ ∑ r, x r * ∑ a, ∑ b, z ^ 2 * (x a * x b) * A a b r := by
    refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hx0 r)
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_left (hAge a b r) (by have := hx0 a; have := hx0 b; positivity)
  -- the left side as a Palm expectation
  have hpm := pmass_pos' (W := W) (x := x) hh hp
  have hsumeq : ∑ r, x r * ∑ a, ∑ b, z ^ 2 * (x a * x b) * (f a b * Wt W a b r * B a b r)
      = z ^ 2 * pmass 2 W x * palm W x (fun a b c => f a b * B a b c) := by
    unfold palm
    rw [mul_assoc, mul_div_cancel₀ _ hpm.ne', Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have hzp : z ^ 2 * pmass 2 W x = t ^ 2 := by
    rw [← hp, hzdef]; field_simp
  have hpalm : palm W x (fun a b c => f a b * B a b c)
      = Real.exp (-(3 * t ^ 2 / 2)) * palm W x (fun a b c => f a b
          * (1 + t * (kk W x h a c + kk W x h b c)) * Real.exp (-(t * sig W x h a b c))) := by
    rw [← palm_smul]
    refine palm_congr fun a b c => ?_
    simp only [hB, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hEF]
  refine le_trans (le_of_eq ?_) hmono
  rw [hsumeq, hzp, hpalm, hfdef, palm_F_sym]
  ring

/-! ### Corollary 6.2 -/

/-- **Corollary 6.2.** For a regular triple pattern with `h² = p`, `0 < τ ≤ 1`, `t_η ≤ 1`,
`t > 0`, `η ≥ 0` and `12 τ η ≤ 1`, assuming (5.1) (`hZab`) and the lower bound `hEv` for the
event of the paragraph "The term `F'`",
`Δ + z V_res ≥ 2(1 - 8τη) D + 2η t² e^{-3t²/2} E*[(Y + tH) e^{-tσ}]/3
  - 2η² t [(1 + 7t²/2) λ + 2t Q₂ + t³ - Θ_t]`. -/
theorem trade (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hreg : Regular 2 W x) {h τ tη t η : ℝ} (hh : 0 < h)
    (hp : h ^ 2 = pmass 2 W x) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (htη1 : tη ≤ 1) (ht : 0 < t)
    (hZab : ∀ a b, ZF 2 W x h t (unit a + unit b)
      ≤ Real.exp (-(t * Real.exp (-(t ^ 2) / 2) * kk W x h a b)))
    (hEv : ∀ a b r, W (tri a b r) →
      Real.exp (-(3 * t ^ 2 / 2) - t * sig W x h a b r) * (1 + t * (kk W x h a r + kk W x h b r))
        ≤ expect (lists 2 W) x (t / h) (fun n => ind (Ev W a b r n)))
    (hη : 0 ≤ η) (hτη : 12 * τ * η ≤ 1) :
    2 * (1 - 8 * τ * η) * DF 2 W x h t
        + 2 * η * (t ^ 2 * Real.exp (-(3 * t ^ 2 / 2)) * palm W x (fun a b c =>
          (Ysum W x h τ a b c + t * Hsum W x h τ a b c) * Real.exp (-(t * sig W x h a b c))) / 3)
        - 2 * η ^ 2 * t * ((1 + 7 * t ^ 2 / 2) * lam W x h τ + 2 * t * Q2 W x h τ + t ^ 3
          - Theta W x h τ tη t)
      ≤ ΔF 2 W x h t + t / h * VresF 2 W x h t := by
  classical
  set z := t / h with hzdef
  set L := lists 2 W
  set f := ff W x h τ with hfdef
  have hS := lists_down_add (W := W) hdiag
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hz' : 0 < z := div_pos ht hh
  have hZ := partition_lists_pos hdiag hx hh ht
  have hf0 : ∀ a b, 0 ≤ f a b := ff_nonneg hx0 hh hτ.le
  have hfsym : ∀ a b, f a b = f b a := ff_symm
  have hfτ : ∀ a b, f a b ≤ τ := ff_le_tau
  -- the pointwise inequality, summed over the root
  have hpt : ∀ n ∈ L, (fun n => 2 * (1 - 8 * τ * η) * ∑ r, x r * ind (TwoDisjoint 2 W n r)
        + 2 * η * ∑ r, x r * Fcnt W f n r) n
      ≤ (fun n => ∑ r, x r * dcnt W n r - 2 * η * ∑ r, x r * Pcnt W f n r) n := by
    intro n hn
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have := pointwise_count hdiag hf0 hfsym hτ.le hfτ hη hτη hn r
    have hxr := hx0 r
    nlinarith [mul_le_mul_of_nonneg_left this hxr]
  have hE := expect_mono hz'.le hx0 hZ hpt
  have hD : expect L x z (fun n => ∑ r, x r * ind (TwoDisjoint 2 W n r)) = DF 2 W x h t := by
    unfold DF disj
    refine expect_congr fun n _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases hT : TwoDisjoint 2 W n r
    · rw [ind_of hT]; simp [hT]
    · rw [ind_of_not hT]; simp [hT]
  have eL : expect L x z (fun n => 2 * (1 - 8 * τ * η) * ∑ r, x r * ind (TwoDisjoint 2 W n r)
        + 2 * η * ∑ r, x r * Fcnt W f n r)
      = 2 * (1 - 8 * τ * η) * DF 2 W x h t
        + 2 * η * expect L x z (fun n => ∑ r, x r * Fcnt W f n r) := by
    rw [expect_add, expect_mul_left, expect_mul_left, hD]
  have eR : expect L x z (fun n => ∑ r, x r * dcnt W n r - 2 * η * ∑ r, x r * Pcnt W f n r)
      = ΔF 2 W x h t
        - 2 * η * expect L x z (fun n => Sstat L x z f n * ins L x n) := by
    rw [expect_sub', expect_mul_left, expect_dcnt hdiag hx hsum hh ht, expect_Pcnt hdiag hfsym]
  rw [eL, eR] at hE
  -- the residual bound
  have hN : 0 < var L x z lenR := by
    rw [var_len_eq hdiag]
    exact mul_pos hz' (w_sub_u_pos hdiag (by norm_num) hx hsum hh ht)
  have hq := vres_quadratic hz'.le hx0 hZ hz' hN (ins L x) (Sstat L x z f)
    (expect_Sstat (x := x) (z := z) hS hfsym) (expect_len_Sstat (x := x) (z := z) hS hfsym) η
  rw [← VresF_eq_vres] at hq
  have hq' : -2 * η * expect L x z (fun n => Sstat L x z f n * ins L x n)
      - η ^ 2 * expect L x z (fun n => Sstat L x z f n ^ 2) / z ≤ z * VresF 2 W x h t := hq
  -- the second moment
  have hnorm := norm_bound hdiag hx hsum hreg hh hp hτ hτ1 htη1 ht hZab (tη := tη)
  set Bn := (1 + 7 * t ^ 2 / 2) * lam W x h τ + 2 * t * Q2 W x h τ + t ^ 3 - Theta W x h τ tη t
  have hzh : z * h = t := by rw [hzdef]; field_simp
  have hS2 : expect L x z (fun n => Sstat L x z f n ^ 2) / z ≤ 2 * t * Bn := by
    rw [div_le_iff₀ hz']
    calc expect L x z (fun n => Sstat L x z f n ^ 2) ≤ 2 * z ^ 2 * h * Bn := hnorm
      _ = 2 * t * Bn * z := by rw [← hzh]; ring
  have hF : _ ≤ expect L x z (fun n => ∑ r, x r * Fcnt W f n r) :=
    expect_Fcnt_ge hdiag hx hh hp hτ.le ht hEv (τ := τ)
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
  have k1 : η ^ 2 * expect L x z (fun n => Sstat L x z f n ^ 2) / z ≤ η ^ 2 * (2 * t * Bn) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hS2 hη2
  have k2 := mul_le_mul_of_nonneg_left hF hη
  linarith

end

end S6

end Papers.turan_poisson_insertion
