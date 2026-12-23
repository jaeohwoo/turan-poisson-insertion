/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Assembled
public import Papers.turan_poisson_insertion.S7Score
public import Papers.turan_poisson_insertion.S7KernelA
public import Papers.turan_poisson_insertion.S7KernelI
public import Papers.turan_poisson_insertion.S7KernelJ
public import Papers.turan_poisson_insertion.Final

/-!
# The triple-system constant (§7) and the finite theorem for `r = 3`

* `reduction_7_2`: Lemma 7.1 with `T = t_max`, Lemma 5.3, `(1 - β)² ≥ 2y(1 - β) - y²` and the
  certified bounds `IloL i ≤ I_i`, `J_i ≤ JhiL i` give `1 - 2/(A²p) ≥ E* score`.
* `triple_constant`: with `score > 0.04248` on `[0, ∞)³` (`score_gt`, the kernel-checked
  certificate), `A²p ≥ 2/(1 - 0.04248)`, i.e. `A²p/6 ≥ 12500/35907`.
* `theorem_1_1_finite_triples`: the finite form of Theorem 1.1 for `r = 3` with
  `ε₃ = 0.04248`, analogous to `Final.lean: theorem_1_1_finite`.

The inputs from Sections 5 and 6 enter only through `S7Inputs` (see `S7Defs.lean`).
-/

namespace Papers.turan_poisson_insertion.S7

open Finset Papers.turan_poisson_insertion

public section

/-- The kernel-checked facts of the certificate. -/
theorem certFacts : CertFacts :=
  ⟨FComp_eq, cs0_le, cs1_le, D0Comp_eq, D1Comp_eq, DaComp_eq, V0Comp_eq, P0Comp_eq,
    checkAll_true⟩

theorem Ilow_le {i : ℕ} (hi : i < 4) : (IloL i : ℝ) ≤ IR i (tmaxQ : ℝ) := by
  refine le_trans ?_ (IR_ge i)
  have : IloL i ≤ IlowComp i := by
    interval_cases i
    exacts [Ilow_0, Ilow_1, Ilow_2, Ilow_3]
  exact_mod_cast this

theorem Jup_le {i : ℕ} (hi : i < 4) : JR i (tmaxQ : ℝ) ≤ (JhiL i : ℝ) := by
  refine le_trans (JR_le i) ?_
  have : JupComp i ≤ JhiL i := by
    interval_cases i
    exacts [Jup_0, Jup_1, Jup_2, Jup_3]
  exact_mod_cast this

variable {X : Type*} [Fintype X] [DecidableEq X] {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

theorem palmK_finsum (F : ℕ → ℝ → ℝ → ℝ → ℝ) (s : Finset ℕ) :
    palmK W x h (fun a b c => ∑ i ∈ s, F i a b c) = ∑ i ∈ s, palmK W x h (F i) := by
  unfold palmK palmE
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem palmK_ind (hp : 0 < pmass 2 W x) (d : ℝ) :
    palmK W x h (fun a b c => if mx3 a b c ≤ d then 1 else 0) = 1 - betaD W x h d := by
  unfold betaD
  have : palmK W x h (fun a b c => (if mx3 a b c ≤ d then (1 : ℝ) else 0)
      + (if d < mx3 a b c then 1 else 0)) = 1 := by
    rw [show (fun a b c => (if mx3 a b c ≤ d then (1 : ℝ) else 0)
        + (if d < mx3 a b c then 1 else 0)) = fun _ _ _ => (1 : ℝ) from by
      funext a b c
      by_cases hm : mx3 a b c ≤ d
      · simp [hm, not_lt.2 hm]
      · simp [hm, not_le.1 hm]]
    exact palmK_const hp 1
  rw [palmK_add] at this
  linarith

/-- **§7.2, reduction to the one-dimensional score (7.2)**: `1 - 2/(A²p) ≥ E* score`. -/
theorem reduction_7_2 (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hh : 0 < h) (hhp : h ^ 2 = pmass 2 W x) {M : ℝ → ℝ}
    (hin : S7Inputs W x h M) :
    palmK W x h scoreR ≤ 1 - 2 / ((Amax 2 W : ℝ) ^ 2 * pmass 2 W x) := by
  have L := lemma_7_1 hdiag hx hsum hh hhp hin teta_le_tmax
  have hp : 0 < pmass 2 W x := pmass_pos hdiag hx hsum
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  -- the Palm average of the score
  have hrow : ∀ i, palmK W x h (fun a b c => if mx3 a b c ≤ (dQ i : ℝ)
        then rowTR i (sig3 a b c) else 0)
      = (rowA i : ℝ) * (1 - betaD W x h (dQ i)) - (rowB i : ℝ) * lamD W x h (dQ i) := by
    intro i
    rw [← palmK_ind hp, lamD]
    rw [show (rowA i : ℝ) * (palmK W x h fun a b c => if mx3 a b c ≤ (dQ i : ℝ) then 1 else 0)
        - (rowB i : ℝ) * (1 / 3 * palmK W x h fun a b c =>
          if mx3 a b c ≤ (dQ i : ℝ) then sig3 a b c else 0)
        = (palmK W x h fun a b c => (rowA i : ℝ) *
            (if mx3 a b c ≤ (dQ i : ℝ) then 1 else 0))
          - (palmK W x h fun a b c => (rowB i : ℝ) / 3 *
            (if mx3 a b c ≤ (dQ i : ℝ) then sig3 a b c else 0)) by
      rw [palmK_mul_left, palmK_mul_left]; ring, ← palmK_sub]
    refine palmK_congr' fun a b c => ?_
    unfold rowTR
    split_ifs <;> ring
  have hscore : palmK W x h scoreR = (baseQ : ℝ) + 1 / 3 * palmK W x h Phi
      + ∑ i ∈ range 4, ((rowA i : ℝ) * (1 - betaD W x h (dQ i))
        - (rowB i : ℝ) * lamD W x h (dQ i)) := by
    have e : scoreR = fun a b c => ((fun _ _ _ => (baseQ : ℝ)) a b c
        + (fun a b c => 1 / 3 * Phi a b c) a b c)
        + ∑ i ∈ range 4, (if mx3 a b c ≤ (dQ i : ℝ) then rowTR i (sig3 a b c) else 0) := by
      funext a b c; unfold scoreR; ring
    rw [e, palmK_add, palmK_add, palmK_const hp, palmK_mul_left, palmK_finsum]
    simp_rw [hrow]
  -- each row
  have hi : ∀ i ∈ range 4, (rowA i : ℝ) * (1 - betaD W x h (dQ i))
        - (rowB i : ℝ) * lamD W x h (dQ i) - (piQ i : ℝ) * (IloL i : ℝ) * (yQ i : ℝ) ^ 2
      ≤ (piQ i : ℝ) * (IR i (tmaxQ : ℝ) * M (dQ i) - JR i (tmaxQ : ℝ) * lamD W x h (dQ i)) := by
    intro i hi
    have hi4 := Finset.mem_range.1 hi
    obtain ⟨hd0, hdt, hpi⟩ := row_facts hi
    have hM0 := hin.M_nonneg _ hd0 hdt
    have hM := hin.lem_M _ hd0 hdt
    have hlam := lamD_nonneg hx0 hh hp (dQ i : ℝ)
    have hI := Ilow_le hi4
    have hJ := Jup_le hi4
    have hIpos : (0 : ℝ) < (IloL i : ℝ) := by
      have h := certFacts.hcheck
      simp only [checkAll, globalOK, Bool.and_eq_true, decide_eq_true_eq] at h
      have h4 := h.1.1.1.1.1.1
      interval_cases i
      · exact_mod_cast h4.1.1.1.2
      · exact_mod_cast h4.1.1.2
      · exact_mod_cast h4.1.2
      · exact_mod_cast h4.2
    set β := betaD W x h (dQ i)
    set lam := lamD W x h (dQ i)
    have k1 : (IloL i : ℝ) * M (dQ i) ≤ IR i (tmaxQ : ℝ) * M (dQ i) :=
      mul_le_mul_of_nonneg_right hI hM0
    have k2 : JR i (tmaxQ : ℝ) * lam ≤ (JhiL i : ℝ) * lam := mul_le_mul_of_nonneg_right hJ hlam
    have k3 : (IloL i : ℝ) * ((1 - β) ^ 2 - 5 * (dQ i : ℝ) * lam) ≤ (IloL i : ℝ) * M (dQ i) :=
      mul_le_mul_of_nonneg_left hM hIpos.le
    have k4 : 0 ≤ (IloL i : ℝ) * ((1 - β) - (yQ i : ℝ)) ^ 2 :=
      mul_nonneg hIpos.le (sq_nonneg _)
    have k5 : (IloL i : ℝ) * (2 * (yQ i : ℝ) * (1 - β) - (yQ i : ℝ) ^ 2
          - 5 * (dQ i : ℝ) * lam) - (JhiL i : ℝ) * lam
        ≤ IR i (tmaxQ : ℝ) * M (dQ i) - JR i (tmaxQ : ℝ) * lam := by nlinarith
    have k6 := mul_le_mul_of_nonneg_left k5 hpi
    unfold rowA rowB
    push_cast
    nlinarith
  have hsumi := Finset.sum_le_sum hi
  rw [Finset.sum_sub_distrib] at hsumi
  have hbase : (baseQ : ℝ) = -Cc - P0R
      - ∑ i ∈ range 4, (piQ i : ℝ) * (IloL i : ℝ) * (yQ i : ℝ) ^ 2 := by
    rw [P0R_L certFacts]
    unfold baseQ CcQ Cc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [hscore, hbase]
  linarith

/-- **The triple-system constant (§7)**: for every regular triple pattern with the inputs of
Sections 5 and 6 (at `h = √p`), `A² p ≥ 2/(1 - 0.04248)`. -/
theorem triple_constant (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) {M : ℝ → ℝ}
    (hin : S7Inputs W x (Real.sqrt (pmass 2 W x)) M) :
    (2 : ℝ) / (1 - 0.04248) ≤ (Amax 2 W : ℝ) ^ 2 * pmass 2 W x := by
  have hp : 0 < pmass 2 W x := pmass_pos hdiag hx hsum
  have hh : 0 < Real.sqrt (pmass 2 W x) := Real.sqrt_pos.2 hp
  have hhp : Real.sqrt (pmass 2 W x) ^ 2 = pmass 2 W x := Real.sq_sqrt hp.le
  have hred := reduction_7_2 hdiag hx hsum hh hhp hin
  have hge : (epsQ : ℝ) ≤ palmK W x (Real.sqrt (pmass 2 W x)) scoreR := by
    rw [← palmK_const (h := Real.sqrt (pmass 2 W x)) hp (epsQ : ℝ)]
    exact palmK_mono (fun a b c ha hb hc => (score_gt certFacts ha hb hc).le)
      (fun i => (hx i).le) hh
  have hA : (0 : ℝ) < (Amax 2 W : ℝ) := by
    exact_mod_cast Amax_pos (ℓ := 2) hdiag (by norm_num) hsum
  have hAp : 0 < (Amax 2 W : ℝ) ^ 2 * pmass 2 W x := by positivity
  have he : (epsQ : ℝ) = 0.04248 := by norm_num [epsQ]
  rw [he] at hge
  have h2 : 2 / ((Amax 2 W : ℝ) ^ 2 * pmass 2 W x) ≤ 1 - 0.04248 := by linarith
  rw [div_le_iff₀ hAp] at h2
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The same bound in the form `A²p/6 ≥ 12500/35907` (`= 2/(6(1 - 0.04248))`). -/
theorem triple_constant' (hdiag : ∀ i, W (Pi.single i (2 + 1))) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) {M : ℝ → ℝ}
    (hin : S7Inputs W x (Real.sqrt (pmass 2 W x)) M) :
    (12500 : ℝ) / 35907 ≤ (Amax 2 W : ℝ) ^ 2 * pmass 2 W x / 6 := by
  have := triple_constant hdiag hx hsum hin
  have e : (12500 : ℝ) / 35907 = (2 / (1 - 0.04248)) / 6 := by norm_num
  rw [e]
  linarith

/-- **Theorem 1.1 for `r = 3` in finite form**, with `ε₃ = 0.04248`: for `2 ≤ a`, `0 < n`, a
`3`-uniform `H` on `Fin n` in which every `(a+1)`-set contains an edge satisfies
`|H| ≥ n³/3! · (2/((1 - 0.04248) a²) - 1 + (n)₃/n³)`. The hypothesis `hS` supplies the inputs
of Sections 5 and 6 for every regular triple pattern. -/
theorem theorem_1_1_finite_triples
    (hS : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (W : (Y → ℕ) → Prop) (x : Y → ℝ),
      (∀ i, W (Pi.single i (2 + 1))) → (∀ i, 0 < x i) → ∑ i, x i = 1 → Regular 2 W x →
        ∃ M : ℝ → ℝ, S7Inputs W x (Real.sqrt (pmass 2 W x)) M)
    (a n : ℕ) (ha : 2 ≤ a) (hn : 0 < n)
    (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = 3)
    (hind : ∀ S : Finset (Fin n), S.card = a + 1 → ∃ e ∈ H, e ⊆ S) :
    (H.card : ℝ) ≥ (n : ℝ) ^ 3 / (Nat.factorial 3) *
      ((2 : ℝ) / (1 - 0.04248) / (a : ℝ) ^ 2 - 1 + (n.descFactorial 3 : ℝ) / (n : ℝ) ^ 3) :=
  corollary_9_1 2 a n _
    (fun Y _ _ W x hdiag hx hsum hreg => by
      obtain ⟨M, hM⟩ := hS Y W x hdiag hx hsum hreg
      exact triple_constant hdiag hx hsum hM)
    H hH hind ha (by norm_num) hn

end

end Papers.turan_poisson_insertion.S7
