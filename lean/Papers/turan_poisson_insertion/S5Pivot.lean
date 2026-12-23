/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S5Psi

/-!
# The stopping rule of Lemma 5.4

For a root `r` and a prefix `m`, `Ad r m` says that the `W^{≤d}`-link of `r` in `m` contains two
disjoint edges. When a new position of label `j` enters the prefix, the stopping rule counts
the three earlier positions `y` that, together with `j`, carry a perfect matching of two
`W^{≤d}`-link edges and no forbidden triple (`Theta`), provided no `W^{≤d}`-link edge of the
prefix contains a position outside these four (`Vst`).

Main results:
* `pivot`: the stopping rule counts every first time at most once:
  `∑_{y ∈ X³} (m)_{cnt y} Θ/6 · 1[Vst] ≤ 1[Ad(m + e_j)] - 1[Ad(m)]`;
* `feas_add`: a feasible list stays feasible after adding four labels carrying no forbidden
  triple when no position completes one of them and no two positions complete a pair.
-/

namespace Papers.turan_poisson_insertion

open Finset Real

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

section defs

variable (W : (X → ℕ) → Prop) (x : X → ℝ) (h d : ℝ)

/-- The `W^{≤d}`-link of `r` in `m` contains two disjoint edges. -/
@[expose] def Ad (r : X) (m : X → ℕ) : Prop :=
  ∃ a b c e, unit a + unit b + unit c + unit e ≤ m ∧ Wle W x h d r a b ∧ Wle W x h d r c e

/-- The four labels `v` carry a perfect matching of two `W^{≤d}`-link edges of `r`. -/
@[expose] def PM (r : X) (v : X → ℕ) : Prop :=
  ∃ a b c e, unit a + unit b + unit c + unit e = v ∧ Wle W x h d r a b ∧ Wle W x h d r c e

/-- `v` carries no forbidden triple. -/
@[expose] def NoTriC (v : X → ℕ) : Prop := ∀ m, m ≤ v → len m = 3 → ¬ W m

/-- The stopping condition: no `W^{≤d}`-link edge of `r` lies in the rest `R` of the prefix or
joins `R` to the four labels `c`. -/
@[expose] def Vst (r : X) (R c : X → ℕ) : Prop :=
  (∀ p q, unit p + unit q ≤ R → ¬ Wle W x h d r p q) ∧
    (∀ p q, 1 ≤ R p → 1 ≤ c q → ¬ Wle W x h d r p q)

/-- The weight `Θ ∈ {0,1}` of three earlier labels `c` together with the new label `j`. -/
@[expose] noncomputable def Theta (r j : X) (c : X → ℕ) : ℝ :=
  indR (PM W x h d r (c + unit j) ∧ NoTriC W (c + unit j))

/-- `F(m) = ∫ 1[Ad r m] dr`, the probability that a fresh root sees two disjoint
`W^{≤d}`-link edges in `m`. -/
@[expose] noncomputable def Fad (m : X → ℕ) : ℝ := ∑ r, x r * indR (Ad W x h d r m)

end defs

variable {W : (X → ℕ) → Prop} {x : X → ℝ} {h d : ℝ}

/-! ### Elementary facts -/

theorem indR_ne_zero {A : Prop} (hA : indR A ≠ 0) : A := by
  by_contra h; exact hA (indR_of_not h)

omit [Fintype X] in
theorem unit_ge_one {a k : X} (hk : 1 ≤ unit a k) : k = a := by
  by_contra h; rw [unit_apply_ne h] at hk; omega

omit [Fintype X] in
theorem supp4 {a b c e k : X} (hk : 1 ≤ (unit a + unit b + unit c + unit e) k) :
    k = a ∨ k = b ∨ k = c ∨ k = e := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3, h4⟩ := hne
  simp only [Pi.add_apply, unit_apply_ne h1, unit_apply_ne h2, unit_apply_ne h3,
    unit_apply_ne h4] at hk
  omega

theorem len_four (a b c e : X) : len (unit a + unit b + unit c + unit e) = 4 := by
  simp only [len_add, len_unit]

omit [Fintype X] in
theorem pair_le_four (a b c e : X) :
    unit a + unit b ≤ unit a + unit b + unit c + unit e ∧
      unit c + unit e ≤ unit a + unit b + unit c + unit e := by
  constructor <;> intro i <;> simp only [Pi.add_apply] <;> omega

theorem Ad_mono {r : X} {m m' : X → ℕ} (hm : m ≤ m') (hA : Ad W x h d r m) :
    Ad W x h d r m' := by
  obtain ⟨a, b, c, e, hle, h1, h2⟩ := hA
  exact ⟨a, b, c, e, hle.trans hm, h1, h2⟩

/-! ### Uniqueness of the counted positions -/

/-- Under the stopping condition, no copy of a link edge's label lies outside the four. -/
theorem R_zero {r p q : X} {R c : X → ℕ} (hV : Vst W x h d r R c) (hE : Wle W x h d r p q)
    (hle : unit p + unit q ≤ R + c) : R p = 0 := by
  by_contra hR
  have hR1 : 1 ≤ R p := Nat.one_le_iff_ne_zero.2 hR
  by_cases hpq : p = q
  · subst hpq
    have h2 := hle p
    simp only [Pi.add_apply, unit_apply_self] at h2
    by_cases hR2 : 2 ≤ R p
    · exact hV.1 p p ((unit_add_unit_le_iff_eq p R).2 hR2) hE
    · exact hV.2 p p hR1 (by omega) hE
  · have h2 := hle q
    simp only [Pi.add_apply, unit_apply_self, unit_apply_ne (Ne.symm hpq)] at h2
    by_cases hRq : 1 ≤ R q
    · exact hV.1 p q ((unit_add_unit_le_iff_ne hpq R).2 ⟨hR1, hRq⟩) hE
    · exact hV.2 p q hR1 (by omega) hE

theorem PM_le {r : X} {v R c : X → ℕ} (hP : PM W x h d r v) (hV : Vst W x h d r R c)
    (hle : v ≤ R + c) : (∀ k, 1 ≤ v k → R k = 0) ∧ v ≤ c := by
  obtain ⟨a, b, c', e, hv, h1, h2⟩ := hP
  obtain ⟨hab, hce⟩ := pair_le_four a b c' e
  rw [hv] at hab hce
  have ra := R_zero hV h1 (hab.trans hle)
  have rb := R_zero hV ((Wle_swap23 r a b).1 h1) ((add_comm (unit b) (unit a) ▸ hab).trans hle)
  have rc := R_zero hV h2 (hce.trans hle)
  have re := R_zero hV ((Wle_swap23 r c' e).1 h2)
    ((add_comm (unit e) (unit c') ▸ hce).trans hle)
  have hR : ∀ k, 1 ≤ v k → R k = 0 := by
    intro k hk
    rw [← hv] at hk
    rcases supp4 hk with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hR, fun k => ?_⟩
  have h3 : v k ≤ R k + c k := hle k
  change v k ≤ c k
  by_cases hk : 1 ≤ v k
  · rw [hR k hk] at h3; omega
  · omega

omit [Fintype X] [DecidableEq X] in
theorem split_eq {m c e : X → ℕ} (hc : c ≤ m) : m + e = (m - c) + (c + e) := by
  funext i
  have hi : c i ≤ m i := hc i
  simp only [Pi.add_apply, Pi.sub_apply]
  omega

omit [Fintype X] [DecidableEq X] in
theorem le_add_same {c m e : X → ℕ} (hc : c ≤ m) : c + e ≤ m + e := by
  intro i
  have hi : c i ≤ m i := hc i
  simp only [Pi.add_apply]
  omega

/-- **The stopping rule counts each first time at most once.** -/
theorem pivot (r j : X) (m : X → ℕ) :
    ∑ y : Fin 3 → X, (descProd m (cnt y) : ℝ) * (Theta W x h d r j (cnt y) / 6) *
        indR (Vst W x h d r (m - cnt y) (cnt y + unit j))
      ≤ indR (Ad W x h d r (m + unit j)) - indR (Ad W x h d r m) := by
  set T : (Fin 3 → X) → ℝ := fun y => (descProd m (cnt y) : ℝ) *
    (Theta W x h d r j (cnt y) / 6) * indR (Vst W x h d r (m - cnt y) (cnt y + unit j))
  have hmono : indR (Ad W x h d r m) ≤ indR (Ad W x h d r (m + unit j)) :=
    indR_mono (Ad_mono fun i => Nat.le_add_right _ _)
  -- a nonzero term is a valid configuration
  have valid : ∀ y, T y ≠ 0 → cnt y ≤ m ∧ (PM W x h d r (cnt y + unit j) ∧
      NoTriC W (cnt y + unit j)) ∧ Vst W x h d r (m - cnt y) (cnt y + unit j) := by
    intro y hy
    have h1 : (descProd m (cnt y) : ℝ) ≠ 0 := fun h0 => hy (by simp only [T, h0, zero_mul])
    have h2 : Theta W x h d r j (cnt y) ≠ 0 := fun h0 => hy (by simp only [T, h0]; ring)
    have h3 : indR (Vst W x h d r (m - cnt y) (cnt y + unit j)) ≠ 0 :=
      fun h0 => hy (by simp only [T, h0, mul_zero])
    exact ⟨descProd_ne_zero.1 (by exact_mod_cast h1), indR_ne_zero h2, indR_ne_zero h3⟩
  by_cases hex : ∃ y, T y ≠ 0
  · obtain ⟨ys, hys⟩ := hex
    obtain ⟨hle, ⟨hPM, -⟩, hV⟩ := valid ys hys
    have hsp := split_eq (e := unit j) hle
    -- the right side is one
    have hAd : Ad W x h d r (m + unit j) := by
      obtain ⟨a, b, c, e, hv, h1, h2⟩ := hPM
      exact ⟨a, b, c, e, hv ▸ le_add_same hle, h1, h2⟩
    have hnAd : ¬ Ad W x h d r m := by
      rintro ⟨a, b, c, e, hv, h1, h2⟩
      have hV' : Vst W x h d r (m - cnt ys) (cnt ys) := by
        refine ⟨hV.1, fun p q hp hq => hV.2 p q hp ?_⟩
        have : cnt ys q ≤ (cnt ys + unit j) q := Nat.le_add_right _ _
        omega
      have hm : m = (m - cnt ys) + cnt ys := by
        have := split_eq (e := 0) hle
        simpa using this
      have := (PM_le ⟨a, b, c, e, rfl, h1, h2⟩ hV' (hv.trans hm.le)).2
      have hl := len_mono this
      rw [len_four, len_cnt] at hl
      omega
    rw [indR_of hAd, indR_of_not hnAd, sub_zero]
    -- every valid configuration has the same labels, and is counted with weight `cs!/6`
    have hdesc : (descProd m (cnt ys) : ℝ) = descProd (cnt ys) (cnt ys) := by
      have h0 := (PM_le hPM hV ((le_add_same hle).trans hsp.le)).1
      unfold descProd
      push_cast
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : cnt ys k = 0
      · rw [hk]; simp
      · have h5 : (m - cnt ys) k = 0 := h0 k (by
          have : cnt ys k ≤ (cnt ys + unit j) k := Nat.le_add_right _ _
          omega)
        have hk' : cnt ys k ≤ m k := hle k
        have h6 : m k - cnt ys k = 0 := h5
        rw [show m k = cnt ys k by omega]
    have hterm : ∀ y, T y ≤
        (if cnt y = cnt ys then (descProd (cnt ys) (cnt ys) : ℝ) else 0) / 6 := by
      intro y
      by_cases hy : T y = 0
      · rw [hy]
        split_ifs <;> positivity
      · obtain ⟨hle', ⟨hPM', -⟩, hV''⟩ := valid y hy
        have hsp' := split_eq (e := unit j) hle'
        have e1 : cnt y + unit j ≤ cnt ys + unit j :=
          (PM_le hPM' hV ((le_add_same hle').trans hsp.le)).2
        have e2 : cnt ys + unit j ≤ cnt y + unit j :=
          (PM_le hPM hV'' ((le_add_same hle).trans hsp'.le)).2
        have heq : cnt y = cnt ys := by
          funext i
          have h7 : (cnt y + unit j) i ≤ (cnt ys + unit j) i := e1 i
          have h8 : (cnt ys + unit j) i ≤ (cnt y + unit j) i := e2 i
          simp only [Pi.add_apply] at h7 h8
          omega
        simp only [T, heq, hdesc, ite_true]
        have hT1 : Theta W x h d r j (cnt ys) ≤ 1 := indR_le_one _
        have hT0 : 0 ≤ Theta W x h d r j (cnt ys) := indR_nonneg _
        have hI1 := indR_le_one (Vst W x h d r (m - cnt ys) (cnt ys + unit j))
        have hI0 := indR_nonneg (Vst W x h d r (m - cnt ys) (cnt ys + unit j))
        have hD : (0 : ℝ) ≤ descProd (cnt ys) (cnt ys) := by positivity
        have : Theta W x h d r j (cnt ys) / 6 *
            indR (Vst W x h d r (m - cnt ys) (cnt ys + unit j)) ≤ 1 / 6 := by nlinarith
        nlinarith
    calc ∑ y, T y ≤ ∑ y : Fin 3 → X,
          (if cnt y = cnt ys then (descProd (cnt ys) (cnt ys) : ℝ) else 0) / 6 :=
          Finset.sum_le_sum fun y _ => hterm y
      _ = 1 := by
        rw [← Finset.sum_div]
        have := sum_ite_cnt_eq (cnt ys) (len_cnt ys)
        have h6 : ∑ y : Fin 3 → X,
            (if cnt y = cnt ys then (descProd (cnt ys) (cnt ys) : ℝ) else 0) = 6 := by
          have : ((∑ y : Fin 3 → X,
              (if cnt y = cnt ys then descProd (cnt ys) (cnt ys) else 0) : ℕ) : ℝ) = 6 := by
            rw [this]; norm_num [Nat.factorial]
          rw [← this]; push_cast; rfl
        rw [h6]; norm_num
  · push Not at hex
    calc ∑ y, T y = 0 := Finset.sum_eq_zero fun y _ => hex y
      _ ≤ _ := by linarith

/-! ### Feasibility after adding four labels -/

theorem len_one_eq {b : X → ℕ} (hb : len b = 1) : ∃ k, b = unit k := by
  obtain ⟨y, hy⟩ := exists_cnt_eq b hb
  refine ⟨y 0, ?_⟩
  rw [← hy]
  funext i
  simp only [cnt, Fin.sum_univ_one, unit, Pi.single_apply]
  have e0 : (i = y 0) ↔ (y 0 = i) := eq_comm
  simp only [e0]

/-- A feasible list accepts four labels `c'` carrying no forbidden triple if no two positions
complete a label of `c'` and no position completes a pair of `c'`. -/
theorem feas_add (hdiag : ∀ i, W (Pi.single i 3)) {n c' : X → ℕ} (hn : n ∈ lists 2 W)
    (hT : NoTriC W c')
    (h1 : ∀ p q k, unit p + unit q ≤ n → 1 ≤ c' k → ¬ W (unit p + unit q + unit k))
    (h2 : ∀ p v, 1 ≤ n p → v ≤ c' → len v = 2 → ¬ W (unit p + v)) :
    n + c' ∈ lists 2 W := by
  rw [mem_lists hdiag]
  intro m hm hlen hW
  have hnF := (mem_lists hdiag n).1 hn
  obtain ⟨e1, d', he1, hd', rfl⟩ := exists_split_le hm
  have hl : len e1 + len d' = 3 := by rw [← len_add]; exact hlen
  have hle3 : len e1 ≤ 3 := by omega
  interval_cases h4 : len e1
  · rw [(len_eq_zero_iff e1).1 h4, zero_add] at hW
    exact hnF d' hd' (by omega) hW
  · obtain ⟨k, rfl⟩ := len_one_eq h4
    obtain ⟨p, q, rfl⟩ := len_two_eq (show len d' = 2 by omega)
    have hk : 1 ≤ c' k := by have := he1 k; rw [unit_apply_self] at this; exact this
    have e : unit k + (unit p + unit q) = unit p + unit q + unit k := by abel
    exact h1 p q k hd' hk (e ▸ hW)
  · obtain ⟨p, rfl⟩ := len_one_eq (show len d' = 1 by omega)
    have hp : 1 ≤ n p := by have := hd' p; rw [unit_apply_self] at this; exact this
    exact h2 p e1 hp he1 h4 (by rw [add_comm]; exact hW)
  · have : d' = 0 := (len_eq_zero_iff d').1 (by omega)
    rw [this, add_zero] at hW
    exact hT e1 he1 h4 hW

/-! ### Sub-multisets of four labels -/

omit [Fintype X] in
theorem cntS_singleton {ι : Type*} (y : ι → X) (k : ι) : cntS y {k} = unit (y k) := by
  funext i
  simp only [cntS, Finset.sum_singleton, unit, Pi.single_apply]
  by_cases hi : i = y k
  · simp [hi]
  · simp [hi, Ne.symm hi]

omit [Fintype X] in
theorem cntS_four (a b c e : X) :
    cntS ![a, b, c, e] univ = unit a + unit b + unit c + unit e := by
  funext i
  simp only [cntS, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Pi.add_apply, unit, Pi.single_apply,
    @eq_comm _ i]
  rfl

theorem card3_cases : ∀ T : Finset (Fin 4), T.card = 3 →
    T = insert 1 (insert 2 {3}) ∨ T = insert 0 (insert 2 {3}) ∨ T = insert 0 (insert 1 {3}) ∨
      T = insert 0 (insert 1 {2}) := by decide

theorem card2_cases : ∀ T : Finset (Fin 4), T.card = 2 →
    T = insert 0 {1} ∨ T = insert 0 {2} ∨ T = insert 0 {3} ∨ T = insert 1 {2} ∨
      T = insert 1 {3} ∨ T = insert 2 {3} := by decide

theorem sub_three_gen (w : Fin 4 → X) {v : X → ℕ} (hv : v ≤ cntS w univ) (hl : len v = 3) :
    v = unit (w 1) + unit (w 2) + unit (w 3) ∨ v = unit (w 0) + unit (w 2) + unit (w 3) ∨
      v = unit (w 0) + unit (w 1) + unit (w 3) ∨ v = unit (w 0) + unit (w 1) + unit (w 2) := by
  classical
  obtain ⟨T, -, rfl⟩ := exists_cntS_eq _ _ v hv
  rw [len_cntS] at hl
  rcases card3_cases T hl with rfl | rfl | rfl | rfl
  · left
    rw [cntS_insert _ (by decide), cntS_insert _ (by decide), cntS_singleton]; abel
  · right; left
    rw [cntS_insert _ (by decide), cntS_insert _ (by decide), cntS_singleton]; abel
  · right; right; left
    rw [cntS_insert _ (by decide), cntS_insert _ (by decide), cntS_singleton]; abel
  · right; right; right
    rw [cntS_insert _ (by decide), cntS_insert _ (by decide), cntS_singleton]; abel

theorem sub_two_gen (w : Fin 4 → X) {v : X → ℕ} (hv : v ≤ cntS w univ) (hl : len v = 2) :
    v = unit (w 0) + unit (w 1) ∨ v = unit (w 0) + unit (w 2) ∨ v = unit (w 0) + unit (w 3) ∨
      v = unit (w 1) + unit (w 2) ∨ v = unit (w 1) + unit (w 3) ∨
      v = unit (w 2) + unit (w 3) := by
  classical
  obtain ⟨T, -, rfl⟩ := exists_cntS_eq _ _ v hv
  rw [len_cntS] at hl
  rcases card2_cases T hl with rfl | rfl | rfl | rfl | rfl | rfl
  · left
    rw [cntS_insert _ (by decide), cntS_singleton]; abel
  · right; left
    rw [cntS_insert _ (by decide), cntS_singleton]; abel
  · right; right; left
    rw [cntS_insert _ (by decide), cntS_singleton]; abel
  · right; right; right; left
    rw [cntS_insert _ (by decide), cntS_singleton]; abel
  · right; right; right; right; left
    rw [cntS_insert _ (by decide), cntS_singleton]; abel
  · right; right; right; right; right
    rw [cntS_insert _ (by decide), cntS_singleton]; abel

/-- A three-label sub-multiset of `a, b, c, e` omits one of them. -/
theorem sub_three {a b c e : X} {v : X → ℕ} (hv : v ≤ unit a + unit b + unit c + unit e)
    (hl : len v = 3) :
    v = unit b + unit c + unit e ∨ v = unit a + unit c + unit e ∨ v = unit a + unit b + unit e ∨
      v = unit a + unit b + unit c :=
  sub_three_gen ![a, b, c, e] (by rw [cntS_four]; exact hv) hl

/-- A two-label sub-multiset of `a, b, c, e` is one of the six pairs. -/
theorem sub_two {a b c e : X} {v : X → ℕ} (hv : v ≤ unit a + unit b + unit c + unit e)
    (hl : len v = 2) :
    v = unit a + unit b ∨ v = unit a + unit c ∨ v = unit a + unit e ∨ v = unit b + unit c ∨
      v = unit b + unit e ∨ v = unit c + unit e :=
  sub_two_gen ![a, b, c, e] (by rw [cntS_four]; exact hv) hl

/-- The four-triple form of "no forbidden triple" implies the count form. -/
theorem noTriC_of_noTri {a b c e : X} (hT : NoTri W a b c e) :
    NoTriC W (unit a + unit b + unit c + unit e) := by
  intro v hv hl hW
  obtain ⟨t1, t2, t3, t4⟩ := hT
  rcases sub_three hv hl with rfl | rfl | rfl | rfl
  · exact t4 hW
  · exact t3 hW
  · exact t2 hW
  · exact t1 hW

end

end Papers.turan_poisson_insertion
