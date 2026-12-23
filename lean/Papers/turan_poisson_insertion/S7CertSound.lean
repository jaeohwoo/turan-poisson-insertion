/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Cert
public import Papers.turan_poisson_insertion.S7Palm

/-!
# Soundness of the rational certificate: the real-analytic bounds

* `IR_ge`: `I_i(t_max) ≥ IlowComp i`, and `JR_le`: `J_i(t_max) ≤ JupComp i`
  (Taylor bounds `E_125(-y) ≤ e^{-y} ≤ E_126(-y)` and exact integration).
* `G0R_ge`, `G1R_ge`: `Γ_j(u) ≥ ∑_i (csExact j)_i u^i` for `u ≥ 0`
  (`e^{-3t²/2} ≥ E_17(-3t²/2) ≥ 1 - 3t²/2 > 0` on `[s, t_η]` and `e^{-tu} ≥ E_55(-tu)`).
* monotonicity and positivity of `B`, `Γ₀`, `Γ₁`, and `B(u) ≥ (1 - E_20(-svu))/v²`.
* `D0R 0 = D0Comp`, `D1R = D1Comp`, `DaR = DaComp`, `V0R = V0Comp`, `P0R = P0Comp`.
-/

namespace Papers.turan_poisson_insertion.S7

open Finset intervalIntegral MeasureTheory Set

public section

/-! ### Elementary facts on the parameters -/

theorem s_pos : (0 : ℝ) < (sQ : ℝ) := by norm_num [sQ]
theorem s_le_teta : (sQ : ℝ) ≤ (tetaQ : ℝ) := by norm_num [sQ, tetaQ]
theorem teta_le_tmax : (tetaQ : ℝ) ≤ (tmaxQ : ℝ) := by norm_num [tetaQ, tmaxQ]

theorem mem_st {t : ℝ} (ht : t ∈ Icc (sQ : ℝ) (tetaQ : ℝ)) : 0 ≤ t ∧ t ≤ (tetaQ : ℝ) :=
  ⟨le_trans s_pos.le ht.1, ht.2⟩

theorem gR_eq_poly {t : ℝ} (ht : t ≤ (tetaQ : ℝ)) : gR t = pevalR gpQ t := by
  rw [gR_of_le ht]; simp [gpQ]; ring

theorem omR_eq_poly {t : ℝ} (ht : t ≤ (tetaQ : ℝ)) :
    omR t = 1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2 := by
  unfold omR; rw [gR_of_le ht]; simp [w1Q, w2Q]; ring

theorem omR_of_ge {t : ℝ} (ht : (tetaQ : ℝ) ≤ t) : omR t = 1 := by
  unfold omR; rw [gR_of_ge ht]; ring

theorem pevalR_upsQ (i : ℕ) (t : ℝ) : pevalR (upsQ i) t = -upsR i t := by
  simp [upsQ, upsR]; ring

theorem upsR_nonneg (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ upsR i t := by
  unfold upsR
  have : (0 : ℝ) ≤ (cQ i : ℝ) := by
    unfold cQ rhoQ kapQ; split <;> norm_num
  positivity

/-! ### The one-pass integral `integ2` -/

theorem ii_pow (j : ℕ) (a b : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ j) volume a b :=
  (continuous_pow j).intervalIntegrable a b

theorem integral_mom (j : ℕ) :
    (∫ t in (sQ : ℝ)..(tetaQ : ℝ), t ^ j * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2))
      + ∫ t in (tetaQ : ℝ)..(tmaxQ : ℝ), t ^ j = (momQ j : ℝ) := by
  have e : (fun t : ℝ => t ^ j * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2))
      = fun t => t ^ j + ((w1Q : ℝ) * t ^ (j + 1) + (w2Q : ℝ) * t ^ (j + 2)) := by
    funext t; ring
  rw [e, intervalIntegral.integral_add (ii_pow _ _ _), intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_pow, integral_pow]
  · unfold momQ; push_cast; ring
  · exact (ii_pow _ _ _).const_mul _
  · exact (ii_pow _ _ _).const_mul _
  · exact ((ii_pow _ _ _).const_mul _).add ((ii_pow _ _ _).const_mul _)

theorem integral_integ2Aux (A : List ℚ) : ∀ j : ℕ,
    (∫ t in (sQ : ℝ)..(tetaQ : ℝ), t ^ j * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2)
        * pevalR A t)
      + (∫ t in (tetaQ : ℝ)..(tmaxQ : ℝ), t ^ j * pevalR A t) = (integ2Aux j A : ℝ) := by
  induction A with
  | nil => intro j; simp [integ2Aux]
  | cons a A ih =>
    intro j
    have e1 : (fun t : ℝ => t ^ j * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2) * pevalR (a :: A) t)
        = fun t => (a : ℝ) * (t ^ j * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2))
          + t ^ (j + 1) * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2) * pevalR A t := by
      funext t; simp only [pevalR_cons]; ring
    have e2 : (fun t : ℝ => t ^ j * pevalR (a :: A) t)
        = fun t => (a : ℝ) * t ^ j + t ^ (j + 1) * pevalR A t := by
      funext t; simp only [pevalR_cons]; ring
    have c1 : Continuous fun t : ℝ => t ^ j * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2) := by
      fun_prop
    have c2 : Continuous fun t : ℝ =>
        t ^ (j + 1) * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2) * pevalR A t :=
      (by fun_prop : Continuous fun t : ℝ =>
        t ^ (j + 1) * (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2)).mul (continuous_pevalR A)
    have c3 : Continuous fun t : ℝ => t ^ (j + 1) * pevalR A t :=
      (continuous_pow _).mul (continuous_pevalR A)
    rw [e1, e2, intervalIntegral.integral_add ((c1.const_mul _).intervalIntegrable _ _)
      (c2.intervalIntegrable _ _), intervalIntegral.integral_add
      (((continuous_pow j).const_mul _).intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have := ih (j + 1)
    have hm := integral_mom j
    simp only [integ2Aux]
    push_cast
    rw [← this, ← hm]
    ring

theorem integral_integ2 (A : List ℚ) :
    (∫ t in (sQ : ℝ)..(tetaQ : ℝ), (1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2) * pevalR A t)
      + (∫ t in (tetaQ : ℝ)..(tmaxQ : ℝ), pevalR A t) = (integ2 A : ℝ) := by
  have := integral_integ2Aux A 0
  simpa [integ2] using this

/-! ### `I_i` and `J_i` -/

theorem continuous_upsR (i : ℕ) : Continuous (upsR i) := by unfold upsR; fun_prop

theorem IR_split (i : ℕ) :
    IR i (tmaxQ : ℝ) = (∫ t in (sQ : ℝ)..(tetaQ : ℝ), aI i t)
      + ∫ t in (tetaQ : ℝ)..(tmaxQ : ℝ), aI i t := by
  unfold IR
  rw [intervalIntegral.integral_add_adjacent_intervals ((continuous_aI' i).intervalIntegrable _ _)
    ((continuous_aI' i).intervalIntegrable _ _)]
where continuous_aI' (i : ℕ) : Continuous (aI i) := by unfold aI omR upsR; fun_prop

theorem JR_split (i : ℕ) :
    JR i (tmaxQ : ℝ) = (∫ t in (sQ : ℝ)..(tetaQ : ℝ), bJ i t)
      + ∫ t in (tetaQ : ℝ)..(tmaxQ : ℝ), bJ i t := by
  unfold JR
  rw [intervalIntegral.integral_add_adjacent_intervals ((continuous_bJ' i).intervalIntegrable _ _)
    ((continuous_bJ' i).intervalIntegrable _ _)]
where continuous_bJ' (i : ℕ) : Continuous (bJ i) := by unfold bJ omR upsR; fun_prop

theorem cQ_nonneg (i : ℕ) : (0 : ℝ) ≤ (cQ i : ℝ) := by
  unfold cQ rhoQ kapQ; split <;> norm_num

theorem IR_ge (i : ℕ) : (IlowComp i : ℝ) ≤ IR i (tmaxQ : ℝ) := by
  set A := pmul (pexp (upsQ i) 125) [0, 1 / 2, cQ i / 2] with hA
  have hAe : ∀ t, pevalR A t = etay 125 (-upsR i t) * (t / 2 * (1 + (cQ i : ℝ) * t)) := by
    intro t
    rw [hA, pevalR_pmul, pevalR_pexp, pevalR_upsQ]
    simp only [pevalR_cons, pevalR_nil]; push_cast; ring
  have hpt : ∀ t, 0 ≤ t → etay 125 (-upsR i t) * (t / 2 * (1 + (cQ i : ℝ) * t))
      ≤ Real.exp (-upsR i t) * (t / 2 * (1 + (cQ i : ℝ) * t)) := by
    intro t ht
    have := cQ_nonneg i
    exact mul_le_mul_of_nonneg_right (etay_neg_le_exp (by norm_num) (upsR_nonneg i ht))
      (by positivity)
  rw [IR_split, IlowComp, ← integral_integ2]
  have cA : Continuous (pevalR A) := continuous_pevalR A
  have ca : Continuous (aI i) := IR_split.continuous_aI' i
  refine add_le_add ?_ ?_
  · refine intervalIntegral.integral_mono_on s_le_teta
      (((by fun_prop : Continuous fun t : ℝ => 1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2).mul
        cA).intervalIntegrable _ _) (ca.intervalIntegrable _ _) fun t ht => ?_
    obtain ⟨ht0, hte⟩ := mem_st ht
    rw [hAe, aI, ← omR_eq_poly hte, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpt t ht0) (omR_nonneg ht0)
  · refine intervalIntegral.integral_mono_on teta_le_tmax (cA.intervalIntegrable _ _)
      (ca.intervalIntegrable _ _) fun t ht => ?_
    have ht0 : 0 ≤ t := le_trans (by norm_num [tetaQ]) ht.1
    rw [hAe, aI, omR_of_ge ht.1, one_mul]
    exact hpt t ht0

theorem JR_le (i : ℕ) : JR i (tmaxQ : ℝ) ≤ (JupComp i : ℝ) := by
  set A := pmul (pexp (upsQ i) 126) [0, 0, kapQ / 2] with hA
  have hAe : ∀ t, pevalR A t = etay 126 (-upsR i t) * ((kapQ : ℝ) / 2 * t ^ 2) := by
    intro t
    rw [hA, pevalR_pmul, pevalR_pexp, pevalR_upsQ]
    simp only [pevalR_cons, pevalR_nil]; push_cast; ring
  have hpt : ∀ t, 0 ≤ t → Real.exp (-upsR i t) * ((kapQ : ℝ) / 2 * t ^ 2)
      ≤ etay 126 (-upsR i t) * ((kapQ : ℝ) / 2 * t ^ 2) := by
    intro t ht
    have : (0 : ℝ) ≤ (kapQ : ℝ) := by norm_num [kapQ]
    exact mul_le_mul_of_nonneg_right (exp_le_etay_neg (by norm_num) (upsR_nonneg i ht))
      (by positivity)
  rw [JR_split, JupComp, ← integral_integ2]
  have cA : Continuous (pevalR A) := continuous_pevalR A
  have cb : Continuous (bJ i) := JR_split.continuous_bJ' i
  refine add_le_add ?_ ?_
  · refine intervalIntegral.integral_mono_on s_le_teta (cb.intervalIntegrable _ _)
      (((by fun_prop : Continuous fun t : ℝ => 1 + (w1Q : ℝ) * t + (w2Q : ℝ) * t ^ 2).mul
        cA).intervalIntegrable _ _) fun t ht => ?_
    obtain ⟨ht0, hte⟩ := mem_st ht
    rw [hAe, bJ, ← omR_eq_poly hte, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpt t ht0) (omR_nonneg ht0)
  · refine intervalIntegral.integral_mono_on teta_le_tmax (cb.intervalIntegrable _ _)
      (cA.intervalIntegrable _ _) fun t ht => ?_
    have ht0 : 0 ≤ t := le_trans (by norm_num [tetaQ]) ht.1
    rw [hAe, bJ, omR_of_ge ht.1, one_mul]
    exact hpt t ht0

/-! ### `Γ₀` and `Γ₁` -/

/-- `Γ_j(u) = 4 ∫_s^{t_η} t^j g e^{-3t²/2 - tu} dt`. -/
@[expose] noncomputable def GjR (j : ℕ) (u : ℝ) : ℝ :=
  ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * t ^ j * gR t * Real.exp (-(3 * t ^ 2 / 2) - t * u)

theorem G0R_eq (u : ℝ) : G0R u = GjR 0 u := by
  unfold G0R GjR; congr 1; funext t; ring

theorem G1R_eq (u : ℝ) : G1R u = GjR 1 u := by
  unfold G1R GjR; congr 1; funext t; ring

theorem continuous_GjR_integrand (j : ℕ) (u : ℝ) :
    Continuous fun t => 4 * t ^ j * gR t * Real.exp (-(3 * t ^ 2 / 2) - t * u) := by fun_prop

theorem GjR_nonneg (j : ℕ) (u : ℝ) : 0 ≤ GjR j u := by
  unfold GjR
  refine intervalIntegral.integral_nonneg s_le_teta fun t ht => ?_
  have ht0 := (mem_st ht).1
  have := gR_nonneg t
  positivity

theorem GjR_anti (j : ℕ) {u u' : ℝ} (hu : u ≤ u') : GjR j u' ≤ GjR j u := by
  unfold GjR
  refine intervalIntegral.integral_mono_on s_le_teta
    ((continuous_GjR_integrand j u').intervalIntegrable _ _)
    ((continuous_GjR_integrand j u).intervalIntegrable _ _) fun t ht => ?_
  have ht0 := (mem_st ht).1
  have := gR_nonneg t
  have : Real.exp (-(3 * t ^ 2 / 2) - t * u') ≤ Real.exp (-(3 * t ^ 2 / 2) - t * u) :=
    Real.exp_le_exp.2 (by nlinarith)
  gcongr

theorem pevalR_genL (f : ℕ → ℚ) (u : ℝ) (n : ℕ) :
    pevalR (genL f n) u = ∑ i ∈ range n, (f i : ℝ) * u ^ i := by
  induction n generalizing f with
  | zero => simp [genL]
  | succ n ih =>
    simp only [genL, pevalR_cons, ih]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem pevalR_le_of_leList {p q : List ℚ} (hpq : leList p q = true) {u : ℝ} (hu : 0 ≤ u) :
    pevalR p u ≤ pevalR q u := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => simp [leList] at hpq
  | cons a p ih =>
    cases q with
    | nil => simp [leList] at hpq
    | cons b q =>
      simp only [leList, Bool.and_eq_true, decide_eq_true_eq] at hpq
      simp only [pevalR_cons]
      have := ih hpq.2
      have hab : (a : ℝ) ≤ b := by exact_mod_cast hpq.1
      nlinarith

theorem pevalR_FL (hF : FComp = FL) (t : ℝ) :
    pevalR FL t = etay 17 (-(3 * t ^ 2 / 2)) * pevalR gpQ t := by
  rw [← hF, FComp, pevalR_pmul, pevalR_pexp]
  congr 2
  simp; ring

/-- `Γ_j(u) ≥ ∑_i (csExact j)_i u^i` for `u ≥ 0`. -/
theorem GjR_ge (hF : FComp = FL) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    pevalR (csExact j) u ≤ GjR j u := by
  have hlow : ∀ t ∈ Icc (sQ : ℝ) (tetaQ : ℝ),
      4 * t ^ j * pevalR FL t * etay 55 (-(t * u))
        ≤ 4 * t ^ j * gR t * Real.exp (-(3 * t ^ 2 / 2) - t * u) := by
    intro t ht
    obtain ⟨ht0, hte⟩ := mem_st ht
    rw [pevalR_FL hF, ← gR_eq_poly hte]
    have hy : 0 ≤ 3 * t ^ 2 / 2 := by positivity
    have hy1 : 3 * t ^ 2 / 2 ≤ 1 := by
      have : t ^ 2 ≤ (tetaQ : ℝ) ^ 2 := pow_le_pow_left₀ ht0 hte 2
      have : (tetaQ : ℝ) ^ 2 ≤ 2 / 3 := by norm_num [tetaQ]
      linarith
    have hE17 : 0 ≤ etay 17 (-(3 * t ^ 2 / 2)) := by
      have := one_sub_le_etay 8 hy hy1
      norm_num at this ⊢
      linarith
    have hE17' : etay 17 (-(3 * t ^ 2 / 2)) ≤ Real.exp (-(3 * t ^ 2 / 2)) :=
      etay_neg_le_exp (by norm_num) hy
    have hE55 : etay 55 (-(t * u)) ≤ Real.exp (-(t * u)) :=
      etay_neg_le_exp (by norm_num) (mul_nonneg ht0 hu)
    have hg := gR_nonneg t
    rw [show -(3 * t ^ 2 / 2) - t * u = -(3 * t ^ 2 / 2) + -(t * u) by ring, Real.exp_add]
    have h1 : etay 17 (-(3 * t ^ 2 / 2)) * etay 55 (-(t * u))
        ≤ Real.exp (-(3 * t ^ 2 / 2)) * Real.exp (-(t * u)) := by
      calc etay 17 (-(3 * t ^ 2 / 2)) * etay 55 (-(t * u))
          ≤ etay 17 (-(3 * t ^ 2 / 2)) * Real.exp (-(t * u)) :=
            mul_le_mul_of_nonneg_left hE55 hE17
        _ ≤ Real.exp (-(3 * t ^ 2 / 2)) * Real.exp (-(t * u)) :=
            mul_le_mul_of_nonneg_right hE17' (Real.exp_pos _).le
    have h4 : 0 ≤ 4 * t ^ j * gR t := by positivity
    calc 4 * t ^ j * (etay 17 (-(3 * t ^ 2 / 2)) * gR t) * etay 55 (-(t * u))
        = 4 * t ^ j * gR t * (etay 17 (-(3 * t ^ 2 / 2)) * etay 55 (-(t * u))) := by ring
      _ ≤ 4 * t ^ j * gR t * (Real.exp (-(3 * t ^ 2 / 2)) * Real.exp (-(t * u))) :=
          mul_le_mul_of_nonneg_left h1 h4
  have hsum : ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * t ^ j * pevalR FL t * etay 55 (-(t * u))
      = pevalR (csExact j) u := by
    have e : (fun t => 4 * t ^ j * pevalR FL t * etay 55 (-(t * u)))
        = fun t => ∑ i ∈ range 56, ((-1) ^ i * u ^ i / (i.factorial : ℝ) * 4)
            * pevalR (pshift (i + j) FL) t := by
      funext t
      unfold etay
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pevalR_pshift]
      ring
    rw [e, intervalIntegral.integral_finsetSum, csExact, pevalR_genL]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have := integral_pevalR (pshift (i + j) FL) sQ tetaQ
      rw [this]
      push_cast
      ring
    · intro i _
      exact (intervalIntegrable_pevalR _ _ _).const_mul _
  rw [← hsum]
  unfold GjR
  refine intervalIntegral.integral_mono_on s_le_teta ?_
    ((continuous_GjR_integrand j u).intervalIntegrable _ _) hlow
  exact (((continuous_const.mul (continuous_pow j)).mul (continuous_pevalR FL)).mul
    (by unfold etay; fun_prop)).intervalIntegrable _ _

theorem GjR_ge_csL (hF : FComp = FL) {j : ℕ} (hj : leList (csL j) (csExact j) = true)
    {u : ℝ} (hu : 0 ≤ u) : pevalR (csL j) u ≤ GjR j u :=
  le_trans (pevalR_le_of_leList hj hu) (GjR_ge hF j hu)

/-! ### `B` -/

theorem etaQ_cast (n : ℕ) (y : ℚ) : ((etaQ n y : ℚ) : ℝ) = etay n (y : ℝ) := by
  induction n with
  | zero => simp [etaQ, etay]
  | succ n ih => rw [etaQ, etay_succ, ← ih]; push_cast; ring

theorem sv_pos : (0 : ℝ) < (sQ : ℝ) * (vQ : ℝ) := by norm_num [sQ, vQ]
theorem v_pos : (0 : ℝ) < (vQ : ℝ) := by norm_num [sQ, vQ]

theorem BR_mono {u u' : ℝ} (hu : u ≤ u') : BR u ≤ BR u' := by
  unfold BR
  have := sv_pos
  have hv := v_pos
  have : Real.exp (-((sQ : ℝ) * (vQ : ℝ) * u')) ≤ Real.exp (-((sQ : ℝ) * (vQ : ℝ) * u)) :=
    Real.exp_le_exp.2 (by nlinarith)
  gcongr

theorem BlowQ_le {q : ℚ} (hq : 0 ≤ q) : ((BlowQ q : ℚ) : ℝ) ≤ BR (q : ℝ) := by
  unfold BlowQ BR
  push_cast
  rw [etaQ_cast]
  have hv := v_pos
  have hy : 0 ≤ (sQ : ℝ) * (vQ : ℝ) * (q : ℝ) :=
    mul_nonneg sv_pos.le (by exact_mod_cast hq)
  have := exp_le_etay_neg (n := 20) (by norm_num) hy
  push_cast at this ⊢
  gcongr

/-! ### The exact polynomial integrals -/

theorem pevalR_ggQ (t : ℝ) : pevalR ggQ t = pevalR gpQ t ^ 2 := by
  rw [ggQ, pevalR_pmul]; ring

theorem integral_on_st {F : ℝ → ℝ} (P : List ℚ)
    (hFP : ∀ t, 0 ≤ t → t ≤ (tetaQ : ℝ) → F t = pevalR P t) :
    ∫ t in (sQ : ℝ)..(tetaQ : ℝ), F t = (integQ P sQ tetaQ : ℝ) := by
  rw [← integral_pevalR]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le s_le_teta] at ht
  exact hFP t (mem_st ht).1 (mem_st ht).2

theorem D0R_zero : D0R 0 = (D0Comp : ℝ) := by
  unfold D0R D0Comp
  refine integral_on_st _ fun t _ hte => ?_
  rw [pevalR_psmul, pevalR_pmul, pevalR_ggQ, ← gR_eq_poly hte]
  simp; ring

theorem D1R_eq : D1R = (D1Comp : ℝ) := by
  unfold D1R D1Comp
  refine integral_on_st _ fun t _ hte => ?_
  rw [pevalR_psmul, pevalR_pmul, pevalR_ggQ, ← gR_eq_poly hte]
  simp; ring

theorem DaR_eq : DaR = (DaComp : ℝ) := by
  unfold DaR DaComp
  refine integral_on_st _ fun t _ hte => ?_
  rw [pevalR_psmul, pevalR_pmul, pevalR_ggQ, ← gR_eq_poly hte]
  simp; ring

theorem P0R_eq : P0R = (P0Comp : ℝ) := by
  unfold P0R P0Comp
  refine integral_on_st _ fun t _ hte => ?_
  rw [pevalR_psmul, pevalR_pmul, pevalR_ggQ, ← gR_eq_poly hte]
  simp; ring

theorem pevalR_ppow (p : List ℚ) (n : ℕ) (t : ℝ) : pevalR (ppow p n) t = pevalR p t ^ n := by
  induction n with
  | zero => simp [ppow]
  | succ n ih => rw [ppow, pevalR_pmul, ih, pow_succ]

theorem pevalR_vpQ (t : ℝ) : pevalR vpQ t = vpolyR t := by
  unfold vpQ vpolyR
  simp only [pevalR_padd, pevalR_psmul, pevalR_ppow]
  have hu : pevalR utQ t = utR t := by
    simp only [utQ, utR, pevalR_cons, pevalR_nil]; push_cast; ring
  rw [hu]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

theorem V0R_eq : V0R = (V0Comp : ℝ) := by
  unfold V0R V0Comp
  refine integral_on_st _ fun t _ hte => ?_
  rw [pevalR_psmul, pevalR_pmul, pevalR_ggQ, ← gR_eq_poly hte, pevalR_vpQ]
  simp only [vtR, hte, ↓reduceIte]
  simp; ring

end

end Papers.turan_poisson_insertion.S7
