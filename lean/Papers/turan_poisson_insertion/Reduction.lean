/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Endpoints

/-!
# Reduction to regular patterns (regularity part of Lemma 2.1)

Fix a pattern `W` and minimize `p(W, ·)` over the closed simplex. Restricting `W` to the
support of a minimizer `x` increases neither `A` nor `p`. On the support the partial
derivatives of `p` equal `(ℓ + 1) ∫ W(i, b) dx^{⊗ ℓ}(b)` and, by the Lagrange condition, they
are equal. Their `x`-weighted average is `(ℓ + 1) p`, which gives the regularity (2.2).

* `qmass`: the partial mass `q_a(x) = ∫ W(a, b) dx^{⊗ ℓ}(b)`;
* `pmass_eq_sum_qmass`: Euler, `p = ∑ₐ xₐ qₐ`;
* `hasDerivAt_pmass_line`: `d/ds p(x + s v)|₀ = (ℓ + 1) ∑ₐ vₐ qₐ`;
* `qmass_eq_of_isMinOn`: the Lagrange condition at a minimizer;
* `reduction_regular`: the regularity statement of Lemma 2.1.
-/

namespace Papers.turan_poisson_insertion

open Finset Filter Topology Set

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The partial masses -/

variable (ℓ : ℕ) (W : (X → ℕ) → Prop)

open Classical in
/-- The partial mass `q_a(x) = ∫ W(a, b) dx^{⊗ ℓ}(b)`. -/
@[expose] noncomputable def qmass (x : X → ℝ) (a : X) : ℝ :=
  ∑ y : Fin ℓ → X, (∏ j, x (y j)) * if W (cnt y + unit a) then 1 else 0

variable {ℓ W}

omit [Fintype X] in
theorem cnt_insertNth (k : Fin (ℓ + 1)) (a : X) (z : Fin ℓ → X) :
    cnt (Fin.insertNth (α := fun _ => X) k a z) = cnt z + unit a := by
  funext i
  simp only [cnt]
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Pi.add_apply, unit]
  rcases eq_or_ne a i with rfl | h
  · simp [add_comm, cnt]
  · simp [h, Ne.symm h, cnt]

omit [Fintype X] [DecidableEq X] in
theorem prod_erase_insertNth (k : Fin (ℓ + 1)) (a : X) (z : Fin ℓ → X) (f : X → ℝ) :
    ∏ j ∈ univ.erase k, f (Fin.insertNth (α := fun _ => X) k a z j) = ∏ i, f (z i) := by
  rw [Fin.univ_succAbove ℓ k, Finset.erase_cons, Finset.prod_map]
  simp [Fin.insertNth_apply_succAbove]

open Classical in
/-- Freezing the slot `k`: `∑_y (∏_{j ≠ k} x_{y_j}) v_{y_k} W(y) = ∑ₐ vₐ qₐ(x)`. -/
theorem sum_slot (x v : X → ℝ) (k : Fin (ℓ + 1)) :
    ∑ y : Fin (ℓ + 1) → X, (∏ j ∈ univ.erase k, x (y j)) * v (y k) *
        (if W (cnt y) then (1 : ℝ) else 0)
      = ∑ a, v a * qmass ℓ W x a := by
  rw [← (Fin.insertNthEquiv (fun _ => X) k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold qmass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    prod_erase_insertNth, cnt_insertNth]
  ring

/-- Euler's identity `p = ∑ₐ xₐ qₐ(x)`. -/
theorem pmass_eq_sum_qmass (x : X → ℝ) : pmass ℓ W x = ∑ a, x a * qmass ℓ W x a := by
  classical
  rw [← sum_slot x x 0]
  unfold pmass
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_erase_mul (f := fun j => x (y j)) _ (Finset.mem_univ _)]

/-- The directional derivative: `d/ds p(x + s v)|_{s=0} = (ℓ + 1) ∑ₐ vₐ qₐ(x)`. -/
theorem hasDerivAt_pmass_line (x v : X → ℝ) :
    HasDerivAt (fun s : ℝ => pmass ℓ W (x + s • v))
      ((ℓ + 1 : ℝ) * ∑ a, v a * qmass ℓ W x a) 0 := by
  classical
  have hj : ∀ (y : Fin (ℓ + 1) → X) (j : Fin (ℓ + 1)),
      HasDerivAt (fun s : ℝ => (x + s • v) (y j)) (v (y j)) 0 := by
    intro y j
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (v (y j))).const_add (x (y j))
    simpa using this
  have H := HasDerivAt.fun_sum (u := univ) fun y _ =>
    (HasDerivAt.fun_finsetProd (u := univ) fun j _ => hj y j).mul_const
      (if W (cnt y) then (1 : ℝ) else 0)
  unfold pmass
  convert H using 1
  simp only [zero_smul, add_zero, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sum_slot]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The simplex and the Lagrange condition -/

/-- The closed simplex of probability vectors on `X`. -/
@[expose] def simplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

omit [DecidableEq X] in
theorem isCompact_simplex : IsCompact (simplex X) := by
  have hc : IsCompact (Set.univ.pi fun _ : X => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : X → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : X → ℝ | ∑ i, x i = 1} := isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · rintro x ⟨h0, h1⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro i
    refine ⟨h0 i, ?_⟩
    rw [← h1]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

theorem continuous_pmass : Continuous fun x : X → ℝ => pmass ℓ W x := by
  classical
  unfold pmass
  fun_prop

/-- **The Lagrange condition**: at a minimizer of `p` on the simplex, `qᵢ = qⱼ` on the
support. -/
theorem qmass_eq_of_isMinOn {x : X → ℝ} (hmin : IsMinOn (fun y => pmass ℓ W y) (simplex X) x)
    (hx : x ∈ simplex X) {i j : X} (hi : 0 < x i) (hj : 0 < x j) :
    qmass ℓ W x i = qmass ℓ W x j := by
  set v : X → ℝ := Pi.single i 1 - Pi.single j 1 with hv
  have hD := hasDerivAt_pmass_line (ℓ := ℓ) (W := W) x v
  have hloc : IsLocalMin (fun s : ℝ => pmass ℓ W (x + s • v)) 0 := by
    have hnhds : Ioo (-x i) (x j) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hj
    unfold IsLocalMin IsMinFilter
    filter_upwards [hnhds] with s hs
    simp only [zero_smul, add_zero]
    refine hmin ⟨fun a => ?_, ?_⟩
    · simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
      have := hx.1 a
      have h1 := hs.1
      have h2 := hs.2
      split_ifs with e1 e2 e2 <;> subst_vars <;> norm_num <;> linarith
    · simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [hx.2]
  have h0 := hloc.hasDerivAt_eq_zero hD
  have hsum : ∑ a, v a * qmass ℓ W x a = qmass ℓ W x i - qmass ℓ W x j := by
    simp [hv, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  rw [hsum] at h0
  have hne : (ℓ + 1 : ℝ) ≠ 0 := by positivity
  have := (mul_eq_zero.1 h0).resolve_left hne
  linarith

/-! ### Restriction to a support -/

section restrict

variable {P : X → Prop} [DecidablePred P]

/-- Extension by zero of a count vector on the subtype `{i // P i}`. -/
@[expose] def extZ (P : X → Prop) [DecidablePred P] (m : {i // P i} → ℕ) : X → ℕ :=
  fun i => if h : P i then m ⟨i, h⟩ else 0

omit [Fintype X] [DecidableEq X] in
theorem extZ_val (m : {i // P i} → ℕ) (t : {i // P i}) : extZ P m t.1 = m t := by
  simp [extZ, t.2]

omit [Fintype X] [DecidableEq X] in
theorem extZ_out (m : {i // P i} → ℕ) {i : X} (h : ¬ P i) : extZ P m i = 0 := by
  simp [extZ, h]

omit [Fintype X] in
theorem cnt_val {k : ℕ} (y : Fin k → {i // P i}) :
    cnt (fun j => (y j).1) = extZ P (cnt y) := by
  funext i
  by_cases h : P i
  · have e : i = (⟨i, h⟩ : {i // P i}).1 := rfl
    rw [e, extZ_val]
    simp only [cnt]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Subtype.ext_iff]
  · rw [extZ_out _ h]
    simp only [cnt]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (y j).1 ≠ i := fun e => h (e ▸ (y j).2)
    simp [hne]

omit [Fintype X] in
theorem extZ_add_unit (m : {i // P i} → ℕ) (t : {i // P i}) :
    extZ P (m + unit t) = extZ P m + unit t.1 := by
  funext i
  by_cases h : P i
  · simp [extZ, h, unit, Pi.single_apply, Subtype.ext_iff]
  · have hne : i ≠ t.1 := fun e => h (e ▸ t.2)
    simp [extZ, h, unit, hne]

omit [Fintype X] in
theorem extZ_single (t : {i // P i}) (c : ℕ) :
    extZ P (Pi.single t c) = Pi.single t.1 c := by
  funext i
  by_cases h : P i
  · simp [extZ, h, Pi.single_apply, Subtype.ext_iff]
  · have hne : i ≠ t.1 := fun e => h (e ▸ t.2)
    simp [extZ, h, hne]

omit [DecidableEq X] in
theorem len_extZ (m : {i // P i} → ℕ) : len (extZ P m) = len m := by
  unfold len
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective m (extZ P m) ?_
    fun t => (extZ_val m t).symm).symm
  intro i hi
  refine extZ_out m fun h => hi ⟨⟨i, h⟩, rfl⟩

omit [DecidableEq X] in
/-- Sums over tuples of labels: tuples meeting a null label contribute nothing. -/
theorem sum_tuple_restrict (x : X → ℝ) (hP : ∀ i, ¬ P i → x i = 0) (k : ℕ)
    (F : (Fin k → X) → ℝ) :
    ∑ y : Fin k → {i // P i}, (∏ j, x (y j).1) * F (fun j => (y j).1)
      = ∑ y : Fin k → X, (∏ j, x (y j)) * F y := by
  refine Fintype.sum_of_injective (fun y j => (y j).1) ?_ _ _ ?_ fun _ => rfl
  · intro y y' h
    funext j
    exact Subtype.ext (congrFun h j)
  · intro y hy
    have : ∃ j, ¬ P (y j) := by
      by_contra hne
      push Not at hne
      exact hy ⟨fun j => ⟨y j, hne j⟩, rfl⟩
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hP _ hj), zero_mul]

omit [DecidableEq X] in
theorem feasible_extZ {n : {i // P i} → ℕ} (hn : Feasible ℓ (fun m => W (extZ P m)) n) :
    Feasible ℓ W (extZ P n) := by
  intro m hm hlen hW
  have hext : extZ P (fun t => m t.1) = m := by
    funext i
    by_cases h : P i
    · simp [extZ, h]
    · have h1 : m i ≤ extZ P n i := hm i
      rw [extZ_out _ h] at h1
      rw [extZ_out _ h]
      omega
  refine hn (fun t => m t.1) (fun t => ?_) ?_ ?_
  · have := hm t.1
    rwa [extZ_val] at this
  · rw [← len_extZ, hext, hlen]
  · change W (extZ P fun t => m t.1)
    rwa [hext]

theorem Amax_restrict_le (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) :
    Amax ℓ (fun m => W (extZ P m)) ≤ Amax ℓ W := by
  have hdiag' : ∀ t : {i // P i}, W (extZ P (Pi.single t (ℓ + 1))) := fun t => by
    rw [extZ_single]; exact hdiag _
  refine Finset.sup_le fun n hn => ?_
  rw [mem_lists hdiag'] at hn
  have := len_le_Amax ((mem_lists hdiag _).2 (feasible_extZ hn))
  rwa [len_extZ] at this

theorem pmass_restrict (x : X → ℝ) (hP : ∀ i, ¬ P i → x i = 0) :
    pmass ℓ (fun m => W (extZ P m)) (fun t => x t.1) = pmass ℓ W x := by
  classical
  unfold pmass
  rw [← sum_tuple_restrict x hP (ℓ + 1) (fun y => if W (cnt y) then 1 else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [cnt_val]

end restrict

/-! ### The regularity statement of Lemma 2.1 -/

/-- **Lemma 2.1, regularity part.** Every pattern with the diagonal condition and every law
`x` on the simplex can be replaced by a regular pattern `W'` with a law of full support,
without increasing `A` or `p`. -/
theorem reduction_regular (X : Type) [Fintype X] [DecidableEq X] (ℓ : ℕ)
    (W : (X → ℕ) → Prop) (hdiag : ∀ i, W (Pi.single i (ℓ + 1)))
    (x : X → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (W' : (T → ℕ) → Prop) (x' : T → ℝ),
      (∀ i, W' (Pi.single i (ℓ + 1))) ∧ (∀ i, 0 < x' i) ∧ ∑ i, x' i = 1 ∧
      Regular ℓ W' x' ∧ Amax ℓ W' ≤ Amax ℓ W ∧ pmass ℓ W' x' ≤ pmass ℓ W x := by
  obtain ⟨y, hy, hmin⟩ := (isCompact_simplex (X := X)).exists_isMinOn ⟨x, hx, hsum⟩
    (continuous_pmass (ℓ := ℓ) (W := W)).continuousOn
  have hP : ∀ i, ¬ 0 < y i → y i = 0 := fun i h => le_antisymm (not_lt.1 h) (hy.1 i)
  refine ⟨{i // 0 < y i}, inferInstance, inferInstance, fun m => W (extZ (fun i => 0 < y i) m),
    fun t => y t.1, fun t => ?_, fun t => t.2, ?_, ?_, Amax_restrict_le hdiag, ?_⟩
  · change W (extZ _ (Pi.single t (ℓ + 1)))
    rw [extZ_single]
    exact hdiag _
  · rw [← hy.2]
    exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => hP i fun h => hi ⟨⟨i, h⟩, rfl⟩) fun _ => rfl
  · intro t
    rw [pmass_restrict y hP]
    have hq : ∀ b, y b * qmass ℓ W y b = y b * qmass ℓ W y t.1 := by
      intro b
      by_cases hb : 0 < y b
      · rw [qmass_eq_of_isMinOn hmin hy hb t.2]
      · rw [hP b hb, zero_mul, zero_mul]
    rw [pmass_eq_sum_qmass, Finset.sum_congr rfl fun b _ => hq b, ← Finset.sum_mul, hy.2,
      one_mul]
    unfold qmass
    classical
    rw [← sum_tuple_restrict y hP ℓ (fun z => if W (cnt z + unit t.1) then 1 else 0)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [extZ_add_unit, cnt_val]
  · rw [pmass_restrict y hP]
    exact hmin ⟨hx, hsum⟩

end

end Papers.turan_poisson_insertion
