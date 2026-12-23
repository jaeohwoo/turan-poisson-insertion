/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Split
public import Papers.turan_poisson_insertion.S5Pivot

/-!
# The void events of Lemma 5.4 on the split list

Fix a root `r` and four labels `c' = e_a + e_b + e_c + e_e` carrying no forbidden triple. On the
split list (prefix and rest), the following four decreasing events suffice for the counting
event of the proof of Lemma 5.4:
* no two positions complete a label of `c'` (`P1`);
* no position completes a pair of `c'` (`J2`);
* no two prefix positions complete `r` (`P3`);
* no prefix position completes a pair `(r, ·)` with a label of `c'` (`J4`).

Main result:
* `good_prob`: under the split law with threshold `u`, the counting event has probability at
  least `exp(-(4+u²)t²/2 - t(Ξ_o + u Ξ_v))`, by Lemma 5.2 and Lemma 5.1.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The label of a split position. -/
@[expose] def lab : X ⊕ X → X := Sum.elim id id

section defs

variable (W : (X → ℕ) → Prop)

/-- Two positions completing a label of `c'`. -/
@[expose] def P1 (c' : X → ℕ) (p q : X ⊕ X) : Prop :=
  ∃ k, 1 ≤ c' k ∧ W (unit (lab p) + unit (lab q) + unit k)

open Classical in
/-- Positions completing a pair of `c'`. -/
@[expose] noncomputable def J2 (c' : X → ℕ) : Finset (X ⊕ X) :=
  univ.filter fun p => ∃ v, v ≤ c' ∧ len v = 2 ∧ W (unit (lab p) + v)

/-- Two prefix positions completing the root `r`. -/
@[expose] def P3 (r : X) (p q : X ⊕ X) : Prop :=
  ∃ a b, p = Sum.inl a ∧ q = Sum.inl b ∧ W (unit r + unit a + unit b)

open Classical in
/-- Prefix positions completing a pair `(r, k)` with `k` a label of `c'`. -/
@[expose] noncomputable def J4 (r : X) (c' : X → ℕ) : Finset (X ⊕ X) :=
  univ.filter fun p => ∃ a, p = Sum.inl a ∧ ∃ k, 1 ≤ c' k ∧ W (unit r + unit k + unit a)

/-- The intersection of the four void events. -/
@[expose] def GoodEv (r : X) (c' : X → ℕ) (N : X ⊕ X → ℕ) : Prop :=
  NoPair (P1 W c') N ∧ NoneIn (J2 W c') N ∧ NoPair (P3 W r) N ∧ NoneIn (J4 W r c') N

end defs

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h d : ℝ}

/-! ### From the split list to the list -/

omit [Fintype X] in
theorem unit_inl_add (p q : X) :
    liftL (unit p + unit q) = unit (Sum.inl p) + unit (Sum.inl q) := by
  funext i
  cases i with
  | inl k =>
    simp only [liftL, Sum.elim_inl, Pi.add_apply, unit, Pi.single_apply, Sum.inl.injEq]
  | inr k => simp [liftL, unit]

omit [Fintype X] [DecidableEq X] in
theorem single_of_merge {M : X ⊕ X → ℕ} {p : X} (hp : 1 ≤ mergeP M p) :
    ∃ p' : X ⊕ X, lab p' = p ∧ 1 ≤ M p' := by
  simp only [mergeP] at hp
  by_cases h : 1 ≤ M (Sum.inl p)
  · exact ⟨Sum.inl p, rfl, h⟩
  · exact ⟨Sum.inr p, rfl, by omega⟩

omit [Fintype X] in
theorem pair_of_merge {M : X ⊕ X → ℕ} {p q : X} (hle : unit p + unit q ≤ mergeP M) :
    ∃ p' q' : X ⊕ X, lab p' = p ∧ lab q' = q ∧ unit p' + unit q' ≤ M := by
  by_cases hpq : p = q
  · subst hpq
    have h2 := (unit_add_unit_le_iff_eq p _).1 hle
    simp only [mergeP] at h2
    by_cases hl : 2 ≤ M (Sum.inl p)
    · exact ⟨Sum.inl p, Sum.inl p, rfl, rfl, (unit_add_unit_le_iff_eq _ M).2 hl⟩
    · by_cases hr : 2 ≤ M (Sum.inr p)
      · exact ⟨Sum.inr p, Sum.inr p, rfl, rfl, (unit_add_unit_le_iff_eq _ M).2 hr⟩
      · refine ⟨Sum.inl p, Sum.inr p, rfl, rfl, ?_⟩
        exact (unit_add_unit_le_iff_ne Sum.inl_ne_inr M).2 ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := (unit_add_unit_le_iff_ne hpq _).1 hle
    obtain ⟨p', hp', hp1⟩ := single_of_merge h1
    obtain ⟨q', hq', hq1⟩ := single_of_merge h2
    have hne : p' ≠ q' := fun e => hpq (by rw [← hp', ← hq', e])
    exact ⟨p', q', hp', hq', (unit_add_unit_le_iff_ne hne M).2 ⟨hp1, hq1⟩⟩

/-- On a split list of `S2`, the four void events give feasibility of the enlarged list and
the stopping condition for the prefix. -/
theorem good_imp (hdiag : ∀ i, W (Pi.single i 3)) {r : X} {c' : X → ℕ} {N : X ⊕ X → ℕ}
    (hN : N ∈ S2 W) (hT : NoTriC W c') (hG : GoodEv W r c' N) :
    mergeP N + c' ∈ lists 2 W ∧ Vst W x h d r (lowP N) c' := by
  classical
  obtain ⟨g1, g2, g3, g4⟩ := hG
  refine ⟨feas_add hdiag (mem_S2.1 hN) hT ?_ ?_, ?_, ?_⟩
  · intro p q k hle hk hW
    obtain ⟨p', q', hp', hq', hle'⟩ := pair_of_merge hle
    exact g1 p' q' ⟨k, hk, by rw [hp', hq']; exact hW⟩ hle'
  · intro p v hp hv hl hW
    obtain ⟨p', hp', hp1⟩ := single_of_merge hp
    have hmem : p' ∈ J2 W c' := by
      unfold J2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, v, hv, hl, by rw [hp']; exact hW⟩
    have := g2 p' hmem
    omega
  · intro p q hle hE
    have hle' : unit (Sum.inl p) + unit (Sum.inl q) ≤ N := by
      rw [← unit_inl_add, liftL_le_iff]; exact hle
    exact g3 _ _ ⟨p, q, rfl, rfl, Wle_W hE⟩ hle'
  · intro p q hp hq hE
    have hmem : (Sum.inl p : X ⊕ X) ∈ J4 W r c' := by
      unfold J4
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, p, rfl, q, hq, ?_⟩
      have := Wle_W hE
      rwa [(unit3_comm r p q).2] at this
    have := g4 _ hmem
    simp only [lowP] at hp
    omega

theorem good_decr (r : X) (c' : X → ℕ) :
    ∀ N M : X ⊕ X → ℕ, GoodEv W r c' M → N ≤ M → GoodEv W r c' N := by
  intro N M hM hNM
  obtain ⟨g1, g2, g3, g4⟩ := hM
  exact ⟨noPair_decr _ N M g1 hNM, noneIn_decr _ N M g2 hNM, noPair_decr _ N M g3 hNM,
    noneIn_decr _ N M g4 hNM⟩

/-! ### Sums over split positions -/

omit [DecidableEq X] in
theorem sum_lab {z u : ℝ} (f : X → ℝ) :
    ∑ p : X ⊕ X, f (lab p) * ubar x z u p = ∑ p, f p * (z * x p) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [lab, ubar, Sum.elim_inl, Sum.elim_inr, id]
  ring

omit [DecidableEq X] in
theorem sum2_lab {z u : ℝ} (G : X → X → ℝ) :
    ∑ p : X ⊕ X, ∑ q : X ⊕ X, G (lab p) (lab q) * (ubar x z u p * ubar x z u q)
      = ∑ p, ∑ q, G p q * ((z * x p) * (z * x q)) := by
  have e1 : ∀ p : X ⊕ X, ∑ q : X ⊕ X, G (lab p) (lab q) * (ubar x z u p * ubar x z u q)
      = (∑ q, G (lab p) q * (z * x q)) * ubar x z u p := by
    intro p
    rw [← sum_lab (z := z) (u := u) (fun q => G (lab p) q), Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [Finset.sum_congr rfl fun p _ => e1 p,
    sum_lab (z := z) (u := u) (fun p => ∑ q, G p q * (z * x q))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

omit [Fintype X] [DecidableEq X] in
theorem Wi_eq_indR (e : X → ℕ) : Wi W e = indR (W e) := by
  by_cases hw : W e
  · simp [Wi, indR, hw]
  · simp [Wi, indR, hw]

omit [Fintype X] in
theorem indR_four_le {a b c e : X} (Q : X → Prop) :
    indR (∃ k, 1 ≤ (unit a + unit b + unit c + unit e) k ∧ Q k)
      ≤ indR (Q a) + indR (Q b) + indR (Q c) + indR (Q e) := by
  by_cases hx : ∃ k, 1 ≤ (unit a + unit b + unit c + unit e) k ∧ Q k
  · obtain ⟨k, hk, hQ⟩ := hx
    rw [indR_of ⟨k, hk, hQ⟩]
    have ha := indR_nonneg (Q a); have hb := indR_nonneg (Q b)
    have hc := indR_nonneg (Q c); have he := indR_nonneg (Q e)
    rcases supp4 hk with rfl | rfl | rfl | rfl
    · rw [indR_of hQ]; linarith
    · rw [indR_of hQ]; linarith
    · rw [indR_of hQ]; linarith
    · rw [indR_of hQ]; linarith
  · rw [indR_of_not hx]
    have := indR_nonneg (Q a); have := indR_nonneg (Q b)
    have := indR_nonneg (Q c); have := indR_nonneg (Q e)
    linarith

/-! ### The four bounds -/

section bounds

variable (hx0 : ∀ i, 0 ≤ x i) (hreg : Regular 2 W x) {z u : ℝ} (hz : 0 ≤ z) (hu0 : 0 ≤ u)
  (hu1 : u ≤ 1)

include hreg in
theorem pair_mass (k : X) :
    ∑ p, ∑ q, indR (W (unit p + unit q + unit k)) * ((z * x p) * (z * x q))
      = z ^ 2 * pmass 2 W x := by
  rw [← regular3 hreg k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Wi3, Wi_eq_indR, show unit k + unit p + unit q = unit p + unit q + unit k by abel]
  ring

include hx0 hreg hz hu0 hu1 in
theorem bound_P1 (a b c e : X) :
    ∑ p, ∑ q, indR (P1 W (unit a + unit b + unit c + unit e) p q) *
      (ubar x z u p * ubar x z u q) ≤ 4 * (z ^ 2 * pmass 2 W x) := by
  have hub := ubar_nonneg hx0 hz hu0 hu1
  set G : X → X → X → ℝ := fun k p q => indR (W (unit p + unit q + unit k))
  have hle : ∀ p q : X ⊕ X, indR (P1 W (unit a + unit b + unit c + unit e) p q)
      ≤ G a (lab p) (lab q) + G b (lab p) (lab q) + G c (lab p) (lab q)
        + G e (lab p) (lab q) := fun p q => indR_four_le _
  calc _ ≤ ∑ p : X ⊕ X, ∑ q : X ⊕ X, (G a (lab p) (lab q) + G b (lab p) (lab q)
          + G c (lab p) (lab q) + G e (lab p) (lab q)) * (ubar x z u p * ubar x z u q) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_right (hle p q) (mul_nonneg (hub p) (hub q))
    _ = _ := by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [sum2_lab (G a), sum2_lab (G b), sum2_lab (G c), sum2_lab (G e)]
        simp only [G, pair_mass hreg]
        ring

include hreg in
theorem bound_P3 (r : X) :
    ∑ p, ∑ q, indR (P3 W r p q) * (ubar x z u p * ubar x z u q)
      = u ^ 2 * (z ^ 2 * pmass 2 W x) := by
  have hrl : ∀ a q, indR (P3 W r (Sum.inr a) q) = 0 := by
    intro a q; refine indR_of_not ?_; rintro ⟨a', b', ha, -, -⟩; cases ha
  have hlr : ∀ p b, indR (P3 W r p (Sum.inr b)) = 0 := by
    intro p b; refine indR_of_not ?_; rintro ⟨a', b', -, hb, -⟩; cases hb
  have hll : ∀ p q, indR (P3 W r (Sum.inl p) (Sum.inl q)) = Wi3 W r p q := by
    intro p q
    rw [Wi3, Wi_eq_indR]
    congr 1
    apply propext
    exact ⟨fun ⟨a, b, ha, hb, hw⟩ => by cases ha; cases hb; exact hw,
      fun hw => ⟨p, q, rfl, rfl, hw⟩⟩
  have key : ∀ p q, Wi3 W r p q * (ubar x z u (Sum.inl p) * ubar x z u (Sum.inl q))
      = u ^ 2 * z ^ 2 * (x p * x q * Wi3 W r p q) := by
    intro p q; simp only [ubar, Sum.elim_inl]; ring
  simp only [Fintype.sum_sum_type, hrl, hlr, hll, zero_mul, Finset.sum_const_zero, add_zero,
    key, ← Finset.mul_sum]
  rw [regular3 hreg r]
  ring

include hx0 hz hu0 hu1 in
theorem bound_J2 (a b c e : X) :
    ∑ p ∈ J2 W (unit a + unit b + unit c + unit e), ubar x z u p
      ≤ z * (Kp W x a b + Kp W x a c + Kp W x a e + Kp W x b c + Kp W x b e
        + Kp W x c e) := by
  classical
  have hub := ubar_nonneg hx0 hz hu0 hu1
  set G : X → X → X → ℝ := fun a b p => indR (W (unit p + (unit a + unit b)))
  have hle : ∀ p : X ⊕ X, indR (p ∈ J2 W (unit a + unit b + unit c + unit e))
      ≤ G a b (lab p) + G a c (lab p) + G a e (lab p) + G b c (lab p) + G b e (lab p)
        + G c e (lab p) := by
    intro p
    by_cases hp : p ∈ J2 W (unit a + unit b + unit c + unit e)
    · rw [indR_of hp]
      unfold J2 at hp
      rw [Finset.mem_filter] at hp
      obtain ⟨-, v, hv, hl, hW⟩ := hp
      have := fun a b p => indR_nonneg (W (unit p + (unit a + unit b)))
      have h1 := this a b (lab p); have h2 := this a c (lab p); have h3 := this a e (lab p)
      have h4 := this b c (lab p); have h5 := this b e (lab p); have h6 := this c e (lab p)
      rcases sub_two hv hl with rfl | rfl | rfl | rfl | rfl | rfl
      · have : G a b (lab p) = 1 := indR_of hW
        linarith
      · have : G a c (lab p) = 1 := indR_of hW
        linarith
      · have : G a e (lab p) = 1 := indR_of hW
        linarith
      · have : G b c (lab p) = 1 := indR_of hW
        linarith
      · have : G b e (lab p) = 1 := indR_of hW
        linarith
      · have : G c e (lab p) = 1 := indR_of hW
        linarith
    · rw [indR_of_not hp]
      have := fun a b p => indR_nonneg (W (unit p + (unit a + unit b)))
      have h1 := this a b (lab p); have h2 := this a c (lab p); have h3 := this a e (lab p)
      have h4 := this b c (lab p); have h5 := this b e (lab p); have h6 := this c e (lab p)
      linarith
  have hK : ∀ a b : X, ∑ p, G a b p * (z * x p) = z * Kp W x a b := by
    intro a b
    unfold Kp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Wi3, Wi_eq_indR, show unit a + unit b + unit p = unit p + (unit a + unit b) by abel]
    ring
  rw [← sum_indR_mem]
  calc ∑ p, ubar x z u p * indR (p ∈ J2 W (unit a + unit b + unit c + unit e))
      ≤ ∑ p : X ⊕ X, (G a b (lab p) + G a c (lab p) + G a e (lab p) + G b c (lab p)
          + G b e (lab p) + G c e (lab p)) * ubar x z u p :=
        Finset.sum_le_sum fun p _ => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hle p) (hub p)
    _ = _ := by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [sum_lab (G a b), sum_lab (G a c), sum_lab (G a e), sum_lab (G b c), sum_lab (G b e),
          sum_lab (G c e), hK, hK, hK, hK, hK, hK]
        ring

include hx0 hz hu0 in
theorem bound_J4 (r a b c e : X) :
    ∑ p ∈ J4 W r (unit a + unit b + unit c + unit e), ubar x z u p
      ≤ u * z * (Kp W x r a + Kp W x r b + Kp W x r c + Kp W x r e) := by
  classical
  set G : X → X → ℝ := fun k p => indR (W (unit r + unit k + unit p))
  have hle : ∀ p : X, indR ((Sum.inl p : X ⊕ X) ∈ J4 W r (unit a + unit b + unit c + unit e))
      ≤ G a p + G b p + G c p + G e p := by
    intro p
    refine le_trans (indR_mono fun hp => ?_) (indR_four_le (fun k => W (unit r + unit k + unit p)))
    unfold J4 at hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, a', ha', k, hk, hW⟩ := hp
    cases ha'
    exact ⟨k, hk, hW⟩
  have hr : ∀ p : X, (Sum.inr p : X ⊕ X) ∉ J4 W r (unit a + unit b + unit c + unit e) := by
    intro p hp
    unfold J4 at hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, a', ha', -⟩ := hp
    cases ha'
  have hK : ∀ k : X, ∑ p, G k p * (u * (z * x p)) = u * z * Kp W x r k := by
    intro k
    unfold Kp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Wi3, Wi_eq_indR]
    ring
  rw [← sum_indR_mem, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (s := univ) (f := fun p => ubar x z u (Sum.inr p) *
    indR ((Sum.inr p : X ⊕ X) ∈ J4 W r (unit a + unit b + unit c + unit e)))
    (fun p _ => by rw [indR_of_not (hr p)]; ring), add_zero]
  calc ∑ p, ubar x z u (Sum.inl p) * indR ((Sum.inl p : X ⊕ X) ∈
        J4 W r (unit a + unit b + unit c + unit e))
      ≤ ∑ p, (G a p + G b p + G c p + G e p) * (u * (z * x p)) :=
        Finset.sum_le_sum fun p _ => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hle p) (mul_nonneg hu0 (mul_nonneg hz (hx0 p)))
    _ = _ := by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [hK, hK, hK, hK]
        ring

end bounds

/-! ### The probability of the counting event -/

theorem harris_and {I : Type*} [Fintype I] [DecidableEq I] {u : I → ℝ} (hu : ∀ i, 0 ≤ u i)
    {A C : (I → ℕ) → Prop} (hA : ∀ n m, A m → n ≤ m → A n)
    (hC : ∀ n m, C m → n ≤ m → C n) :
    expect (box 2) u 1 (fun n => indR (A n)) * expect (box 2) u 1 (fun n => indR (C n))
      ≤ expect (box 2) u 1 (fun n => indR (A n ∧ C n)) := by
  have := harris 2 hu (decr_ind (s := box 2) hA) (decr_ind (s := box 2) hC)
  simpa only [← indR_and] using this

/-- **The counting event of Lemma 5.4**: for four labels without forbidden triple, under the
split law with threshold `u` the enlarged list is feasible and the stopping condition holds
with probability at least `exp(-(4+u²)t²/2 - t(Ξ_o + u Ξ_v))`. -/
theorem good_prob (hdiag : ∀ i, W (Pi.single i 3)) (hx0 : ∀ i, 0 ≤ x i) (hreg : Regular 2 W x)
    (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) {t u : ℝ} (ht : 0 ≤ t) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (r a b c e : X) (hT : NoTriC W (unit a + unit b + unit c + unit e)) :
    exp (-((4 + u ^ 2) * t ^ 2 / 2 + t * (Xio W x h a b c e + u * Xiv W x h r a b c e)))
      ≤ expect (S2 W) (ubar x (t / h) u) 1 (fun N =>
        indR (mergeP N + (unit a + unit b + unit c + unit e) ∈ lists 2 W ∧
          Vst W x h d r (lowP N) (unit a + unit b + unit c + unit e))) := by
  classical
  set c' := unit a + unit b + unit c + unit e
  set z := t / h
  have hz : 0 ≤ z := div_nonneg ht hh.le
  have hub := ubar_nonneg hx0 hz hu0 hu1
  have hz2 : z ^ 2 * pmass 2 W x = t ^ 2 := by
    rw [← hhp]; simp only [z]; field_simp
  have hzK : ∀ a b, z * Kp W x a b = t * kn W x h a b := by
    intro a b; simp only [z, kn]; ring
  -- the four events
  have e1 := noPair_ge (B := 2) (by norm_num) hub (P1 W c') (fun p q ⟨k, hk, hw⟩ =>
    ⟨k, hk, by rw [show unit (lab q) + unit (lab p) + unit k
      = unit (lab p) + unit (lab q) + unit k by abel]; exact hw⟩)
  have e2 := noneIn_ge 2 hub (J2 W c')
  have e3 := noPair_ge (B := 2) (by norm_num) hub (P3 W r) (fun p q ⟨a, b, ha, hb, hw⟩ =>
    ⟨b, a, hb, ha, by rw [(unit3_comm r a b).2] at hw; exact hw⟩)
  have e4 := noneIn_ge 2 hub (J4 W r c')
  have b1 := bound_P1 hx0 hreg hz hu0 hu1 a b c e
  have b2 := bound_J2 (W := W) hx0 hz hu0 hu1 a b c e
  have b3 := bound_P3 (x := x) (z := z) (u := u) hreg r
  have b4 := bound_J4 (W := W) hx0 hz hu0 r a b c e
  -- the exponent
  have hexp : exp (-((4 + u ^ 2) * t ^ 2 / 2 + t * (Xio W x h a b c e + u * Xiv W x h r a b c e)))
      ≤ exp (-(1 / 2 * ∑ p, ∑ q, indR (P1 W c' p q) * (ubar x z u p * ubar x z u q)))
        * exp (-∑ p ∈ J2 W c', ubar x z u p)
        * exp (-(1 / 2 * ∑ p, ∑ q, indR (P3 W r p q) * (ubar x z u p * ubar x z u q)))
        * exp (-∑ p ∈ J4 W r c', ubar x z u p) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    rw [b3]
    have hXo : z * (Kp W x a b + Kp W x a c + Kp W x a e + Kp W x b c + Kp W x b e
        + Kp W x c e) = t * Xio W x h a b c e := by
      unfold Xio; simp only [mul_add, hzK]
    have hXv : u * z * (Kp W x r a + Kp W x r b + Kp W x r c + Kp W x r e)
        = u * t * Xiv W x h r a b c e := by
      unfold Xiv; rw [mul_assoc]; simp only [mul_add, hzK]; ring
    rw [hXo] at b2
    rw [hXv] at b4
    rw [hz2] at b1
    nlinarith
  -- Harris on the box, then conditioning on `S2`
  have hbox : exp (-(1 / 2 * ∑ p, ∑ q, indR (P1 W c' p q) * (ubar x z u p * ubar x z u q)))
        * exp (-∑ p ∈ J2 W c', ubar x z u p)
        * exp (-(1 / 2 * ∑ p, ∑ q, indR (P3 W r p q) * (ubar x z u p * ubar x z u q)))
        * exp (-∑ p ∈ J4 W r c', ubar x z u p)
      ≤ expect (box 2) (ubar x z u) 1 (fun N => indR (GoodEv W r c' N)) := by
    have d1 := noPair_decr (P1 W c')
    have d2 := noneIn_decr (J2 W c')
    have d3 := noPair_decr (P3 W r)
    have d4 := noneIn_decr (J4 W r c')
    have h12 := harris_and hub d1 d2
    have h123 := harris_and hub (A := fun N => NoPair (P1 W c') N ∧ NoneIn (J2 W c') N)
      (fun n m hm hnm => ⟨d1 n m hm.1 hnm, d2 n m hm.2 hnm⟩) d3
    have h1234 := harris_and hub
      (A := fun N => (NoPair (P1 W c') N ∧ NoneIn (J2 W c') N) ∧ NoPair (P3 W r) N)
      (fun n m hm hnm => ⟨⟨d1 n m hm.1.1 hnm, d2 n m hm.1.2 hnm⟩, d3 n m hm.2 hnm⟩) d4
    have hG : (fun N => indR (GoodEv W r c' N))
        = fun N => indR (((NoPair (P1 W c') N ∧ NoneIn (J2 W c') N) ∧ NoPair (P3 W r) N) ∧
          NoneIn (J4 W r c') N) := by
      funext N; unfold GoodEv; congr 1; apply propext; tauto
    rw [hG]
    have p1 := (exp_pos (-(1 / 2 * ∑ p, ∑ q, indR (P1 W c' p q) *
      (ubar x z u p * ubar x z u q)))).le
    have p2 := (exp_pos (-∑ p ∈ J2 W c', ubar x z u p)).le
    have p3 := (exp_pos (-(1 / 2 * ∑ p, ∑ q, indR (P3 W r p q) *
      (ubar x z u p * ubar x z u q)))).le
    have p4 := (exp_pos (-∑ p ∈ J4 W r c', ubar x z u p)).le
    have nn : ∀ A : (X ⊕ X → ℕ) → Prop,
        0 ≤ expect (box 2) (ubar x z u) 1 (fun N => indR (A N)) := fun A =>
      expect_nonneg zero_le_one hub (partition_box_pos 2 hub) fun _ _ => indR_nonneg _
    have s1 := mul_le_mul e1 e2 p2 (nn _)
    have s2 := mul_le_mul s1 e3 p3 (mul_nonneg (nn _) (nn _))
    have s3 := mul_le_mul s2 e4 p4 (mul_nonneg (mul_nonneg (nn _) (nn _)) (nn _))
    refine s3.trans ?_
    refine le_trans ?_ h1234
    refine mul_le_mul_of_nonneg_right ?_ (nn _)
    refine le_trans ?_ h123
    exact mul_le_mul_of_nonneg_right h12 (nn _)
  have hcond : expect (box 2) (ubar x z u) 1 (fun N => indR (GoodEv W r c' N))
      ≤ expect (S2 W) (ubar x z u) 1 (fun N => indR (GoodEv W r c' N)) :=
    harris_cond 2 hub S2_subset_box (fun n m hm hnm => S2_le hdiag hm hnm) (zero_mem_S2 hdiag)
      (decr_ind (good_decr r c'))
  have hS2 : expect (S2 W) (ubar x z u) 1 (fun N => indR (GoodEv W r c' N))
      ≤ expect (S2 W) (ubar x z u) 1 (fun N =>
        indR (mergeP N + c' ∈ lists 2 W ∧ Vst W x h d r (lowP N) c')) :=
    expect_mono zero_le_one hub (partition_pos _ _ zero_le_one hub (zero_mem_S2 hdiag))
      fun N hN => indR_mono fun hg => good_imp hdiag hN hT hg
  exact hexp.trans (hbox.trans (hcond.trans hS2))

end

end Papers.turan_poisson_insertion
