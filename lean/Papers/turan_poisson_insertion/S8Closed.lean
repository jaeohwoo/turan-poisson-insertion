/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S8Avg

/-!
# Lemma 8.3 and the bound (8.Qcoin)

Sums over the history are bounded entry by entry. We compute the expectation at depth `m` of
every function of the form `F_{G,H}(c,ℋ) = ∑_{(v,s) ∈ ℋ} s G(v,c) + H(c)`: one step maps it to
`F_{G P, H'}`, where `(G P)(v,c) = ∫ P(c,a) G(v,a) da` and `P(a,b) = K(a,b)/p` is the pair
marginal of the Palm law, and

`E_m F_{G,H} = ∫ H dx + ∑_{j < m} ⟨P, G P^j⟩`, `⟨P, G⟩ = ∫∫ P(a,b) G(a,b) da db`.

This is Lemma 8.3(1)–(2) in operator form: the history label of an entry and the current label
are joined by a power of `P`, and strengths and labels are independent. Lemma 8.3(3) is
`E2_iter_le`: `⟨P, G P^j⟩ ≤ ‖P‖₂ ‖G P^j‖₂ ≤ ‖P‖₂ ‖G‖₂` (Cauchy–Schwarz and the contraction
`‖G P‖₂ ≤ ‖G‖₂`), with `‖P‖₂² = Λ/h`, `‖k‖₂² = hΛ` and `‖B₂‖₂² ≤ hΛ`.

Main result: `Ex_Bnd_le`, the bound (8.Qcoin)
`E_m[Avg(bound for 1 - Q)] ≤ [m + (2m + 2) t] Λ` with `t = z h`.
-/

namespace Papers.turan_poisson_insertion.S8

open Finset Set MeasureTheory

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (W : (X → ℕ) → Prop) (x : X → ℝ)

/-- `F_{G,H}(c,ℋ) = ∑_{(v,s) ∈ ℋ} s G(v,c) + H(c)`. -/
@[expose] noncomputable def Fcl (G : X → X → ℝ) (H : X → ℝ) (c : X) (ℋ : List (X × ℝ)) : ℝ :=
  (ℋ.map fun e => cl e.2 * G e.1 c).sum + H c

/-- `(G P)(v,c) = ∑_{a,b} π_c(a,b) (G(v,a) + G(v,b))/2`. -/
@[expose] noncomputable def Gstep (G : X → X → ℝ) (v c : X) : ℝ :=
  ∑ a, ∑ b, πc W x c a b * ((G v a + G v b) / 2)

/-- The new label part after one step. -/
@[expose] noncomputable def Hstep (G : X → X → ℝ) (H : X → ℝ) (c : X) : ℝ :=
  ∑ a, ∑ b, πc W x c a b * ((G c a + G c b) / 4 + G a b / 2 + (H a + H b) / 2)

/-- `⟨P, G⟩ = ∫ x_c ∑_{a,b} π_c(a,b) G(a,b)`, the Palm expectation of `G(a,b)`. -/
@[expose] noncomputable def E2 (G : X → X → ℝ) : ℝ := ∑ c, x c * ∑ a, ∑ b, πc W x c a b * G a b

/-- `‖G‖₂² = ∫∫ G² dx dx`. -/
@[expose] noncomputable def N2 (G : X → X → ℝ) : ℝ := ∑ v, ∑ c, x v * x c * G v c ^ 2

/-- The density `P(a,b) = K(a,b)/p` of the pair marginal of the Palm law. -/
@[expose] noncomputable def Mk (a b : X) : ℝ := Kt W x a b / pmass 2 W x

/-- `B₂(v,c) = ∑_{a,b} π_c(a,b) W(v,a,b)`. -/
@[expose] noncomputable def B2 (v c : X) : ℝ := ∑ a, ∑ b, πc W x c a b * Wt W v a b

variable {W x}

/-! ### The closed forms are `Nice` and are preserved by one step -/

omit [Fintype X] [DecidableEq X] in
theorem abs_list_sum_le (l : List (X × ℝ)) (f : X × ℝ → ℝ) {M : ℝ} (hM : ∀ e, |f e| ≤ M) :
    |(l.map f).sum| ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    exact (abs_add_le _ _).trans (by linarith [hM e])

omit [Fintype X] [DecidableEq X] in
theorem Nice.fcl [Finite X] (G : X → X → ℝ) (H : X → ℝ) : Nice (Fcl G H) := by
  have := Fintype.ofFinite X
  constructor
  · intro c ℋ₀ v ℋ₁
    unfold Fcl
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    fun_prop
  · intro L
    refine ⟨L * ∑ v, ∑ c, |G v c| + ∑ c, |H c|, fun c ℋ hL => ?_⟩
    unfold Fcl
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hL]
      refine abs_list_sum_le ℋ _ fun e => ?_
      rw [abs_mul, abs_of_nonneg (cl_nonneg _)]
      calc cl e.2 * |G e.1 c| ≤ 1 * |G e.1 c| :=
            mul_le_mul_of_nonneg_right (cl_le_one _) (abs_nonneg _)
        _ ≤ ∑ v, ∑ c, |G v c| := by
            rw [one_mul]
            refine (Finset.single_le_sum (f := fun c' => |G e.1 c'|)
              (fun _ _ => abs_nonneg _) (mem_univ c)).trans ?_
            exact Finset.single_le_sum (f := fun v => ∑ c', |G v c'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ e.1)
    · exact Finset.single_le_sum (f := fun c' => |H c'|) (fun _ _ => abs_nonneg _) (mem_univ c)

omit [DecidableEq X] in
theorem sum_sum_list (f : X → X → ℝ) (l : List (X × ℝ)) (g : X × ℝ → X → X → ℝ) :
    ∑ a, ∑ b, f a b * (l.map fun e => g e a b).sum
      = (l.map fun e => ∑ a, ∑ b, f a b * g e a b).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih, mul_add, Finset.sum_add_distrib]

/-- One step maps `F_{G,H}` to `F_{GP, H'}`. -/
theorem Tstep_Fcl (G : X → X → ℝ) (H : X → ℝ) :
    Tstep W x (Fcl G H) = Fcl (Gstep W x G) (Hstep W x G H) := by
  funext c ℋ
  unfold Tstep
  have e : (fun a b θ => (Fcl G H a (ℋ ++ [(c, θ)]) + Fcl G H b (ℋ ++ [(c, θ), (a, 1)])) / 2)
      = fun a b θ => ((ℋ.map fun e => cl e.2 * ((G e.1 a + G e.1 b) / 2)).sum
          + (G a b / 2 + (H a + H b) / 2)) + cl θ * ((G c a + G c b) / 2) := by
    funext a b θ
    unfold Fcl
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, cl_one]
    have : (ℋ.map fun e => cl e.2 * ((G e.1 a + G e.1 b) / 2)).sum
        = ((ℋ.map fun e => cl e.2 * G e.1 a).sum + (ℋ.map fun e => cl e.2 * G e.1 b).sum) / 2 := by
      induction ℋ with
      | nil => simp
      | cons e l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [this]; ring
  rw [e, Avg_affine]
  unfold Fcl Gstep Hstep
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [sum_sum_list]
  have : ∀ (l : List (X × ℝ)), (l.map fun e => ∑ a, ∑ b, πc W x c a b
      * (cl e.2 * ((G e.1 a + G e.1 b) / 2))).sum
      = (l.map fun e => cl e.2 * ∑ a, ∑ b, πc W x c a b * ((G e.1 a + G e.1 b) / 2)).sum := by
    intro l
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [this, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have h2 : ∀ a b, 1 / 2 * (πc W x c a b * ((G c a + G c b) / 2))
      = πc W x c a b * ((G c a + G c b) / 4) := fun a b => by ring
  simp_rw [h2]
  ring

/-! ### Exchangeability of the Palm triple -/

/-- `T₃ φ = p⁻¹ ∑_{c,a,b} x_c x_a x_b W(c,a,b) φ(c,a,b)`. -/
@[expose] noncomputable def T3 (W : (X → ℕ) → Prop) (x : X → ℝ) (φ : X → X → X → ℝ) : ℝ :=
  ∑ c, ∑ a, ∑ b, x c * x a * x b * Wt W c a b * φ c a b / pmass 2 W x

theorem T3_rot (φ : X → X → X → ℝ) : T3 W x φ = T3 W x fun c a b => φ a b c := by
  unfold T3
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  beta_reduce; rw [Wt_rot a b c]; ring

theorem T3_swap (φ : X → X → X → ℝ) : T3 W x φ = T3 W x fun c a b => φ c b a := by
  unfold T3
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Wt_swap23 c a b]; ring

theorem sum_x_sum_πc (φ : X → X → X → ℝ) :
    ∑ c, x c * ∑ a, ∑ b, πc W x c a b * φ c a b = T3 W x φ := by
  unfold T3 πc
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem E2_eq_T3 (G : X → X → ℝ) : E2 W x G = T3 W x fun _ a b => G a b :=
  sum_x_sum_πc _

theorem T3_first (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x) (H : X → ℝ) :
    T3 W x (fun c _ _ => H c) = ∑ c, x c * H c := by
  unfold T3
  refine Finset.sum_congr rfl fun c _ => ?_
  have := regular_sum hreg c
  have e : ∑ a, ∑ b, x c * x a * x b * Wt W c a b * H c / pmass 2 W x
      = x c * H c * (∑ a, ∑ b, x a * x b * Wt W c a b) / pmass 2 W x := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, this]; field_simp

theorem sum_Hstep (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x) (G : X → X → ℝ) (H : X → ℝ) :
    ∑ c, x c * Hstep W x G H c = ∑ c, x c * H c + E2 W x G := by
  have e : ∀ c, Hstep W x G H c = (∑ a, ∑ b, πc W x c a b * G c a) / 4
      + (∑ a, ∑ b, πc W x c a b * G c b) / 4 + (∑ a, ∑ b, πc W x c a b * G a b) / 2
      + (∑ a, ∑ b, πc W x c a b * H a) / 2 + (∑ a, ∑ b, πc W x c a b * H b) / 2 := by
    intro c
    unfold Hstep
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [e, mul_add, Finset.sum_add_distrib]
  have h1 : ∀ φ : X → X → X → ℝ, ∀ k : ℝ, ∑ c, x c * ((∑ a, ∑ b, πc W x c a b * φ c a b) / k)
      = T3 W x φ / k := by
    intro φ k; rw [← sum_x_sum_πc, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_; ring
  rw [h1 (fun c a _ => G c a), h1 (fun c _ b => G c b), h1 (fun _ a b => G a b),
    h1 (fun _ a _ => H a), h1 (fun _ _ b => H b), E2_eq_T3]
  have r1 : T3 W x (fun c a _ => G c a) = T3 W x (fun _ a b => G a b) := by
    rw [T3_rot, T3_rot]
  have r2 : T3 W x (fun c _ b => G c b) = T3 W x (fun _ a b => G a b) := by
    rw [T3_swap, r1]
  have r3 : T3 W x (fun _ a _ => H a) = ∑ c, x c * H c := by
    rw [T3_rot, T3_rot, T3_first hp hreg]
  have r4 : T3 W x (fun _ _ b => H b) = ∑ c, x c * H c := by
    rw [T3_swap, r3]
  rw [r1, r2, r3, r4]; ring

/-- `E_m F_{G,H} = ∫ H dx + ∑_{j<m} ⟨P, G P^j⟩` (Lemma 8.3 in operator form). -/
theorem Ex_Fcl (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x) (m : ℕ) (G : X → X → ℝ)
    (H : X → ℝ) :
    Ex W x m (Fcl G H) = ∑ c, x c * H c + ∑ j ∈ range m, E2 W x ((Gstep W x)^[j] G) := by
  induction m generalizing G H with
  | zero => simp [Ex, Fcl]
  | succ m ih =>
    rw [Ex_succ, Tstep_Fcl, ih, sum_Hstep hp hreg, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    ring

/-! ### The kernel `P` and the norms -/

theorem Gstep_eq (G : X → X → ℝ) (v c : X) :
    Gstep W x G v c = ∑ a, x a * Mk W x c a * G v a := by
  unfold Gstep Mk Kt πc
  have e : ∀ a b, x a * x b * Wt W c a b / pmass 2 W x * ((G v a + G v b) / 2)
      = (x a * x b * Wt W c a b / pmass 2 W x * G v a
        + x b * x a * Wt W c b a / pmass 2 W x * G v b) / 2 := by
    intro a b; rw [Wt_swap23 c b a]; ring
  simp_rw [e, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => x b * x a * Wt W c b a / pmass 2 W x * G v b)]
  have : ∑ a, ∑ b, x a * x b * Wt W c a b / pmass 2 W x * G v a
      = ∑ a, x a * ((∑ b, x b * Wt W c a b) / pmass 2 W x) * G v a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_; ring
  rw [this]; ring

theorem E2_eq (G : X → X → ℝ) : E2 W x G = ∑ a, ∑ b, x a * x b * Mk W x a b * G a b := by
  rw [E2_eq_T3]
  unfold T3 Mk Kt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Wt_rot a b c]; ring

omit [DecidableEq X] in
/-- Jensen for a probability vector: `(∑ wᵢ yᵢ)² ≤ ∑ wᵢ yᵢ²`. -/
theorem sq_sum_le (w y : X → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    (∑ i, w i * y i) ^ 2 ≤ ∑ i, w i * y i ^ 2 := by
  set m := ∑ i, w i * y i
  have h0 : 0 ≤ ∑ i, w i * (y i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have e : ∑ i, w i * (y i - m) ^ 2 = ∑ i, w i * y i ^ 2 - 2 * m * m + m ^ 2 * ∑ i, w i := by
    have : ∀ i, w i * (y i - m) ^ 2 = w i * y i ^ 2 - 2 * m * (w i * y i) + m ^ 2 * w i :=
      fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [e, h1] at h0
  linarith

section norms

variable (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass 2 W x) (hreg : Regular 2 W x)
include hx hp hreg

omit hreg in
theorem Mk_nonneg (a b : X) : 0 ≤ Mk W x a b :=
  div_nonneg (Kt_nonneg hx a b) hp.le

omit hx in
theorem sum_x_Mk (c : X) : ∑ a, x a * Mk W x c a = 1 := by
  unfold Mk
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [regular_Kt hreg c, div_self hp.ne']

/-- The contraction `‖G P‖₂ ≤ ‖G‖₂`. -/
theorem N2_Gstep_le (G : X → X → ℝ) : N2 x (Gstep W x G) ≤ N2 x G := by
  unfold N2
  simp_rw [Gstep_eq]
  calc ∑ v, ∑ c, x v * x c * (∑ a, x a * Mk W x c a * G v a) ^ 2
      ≤ ∑ v, ∑ c, x v * x c * ∑ a, x a * Mk W x c a * G v a ^ 2 := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun c _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx v) (hx c))
        exact sq_sum_le (fun a => x a * Mk W x c a) (fun a => G v a)
          (fun a => mul_nonneg (hx a) (Mk_nonneg hx hp c a)) (sum_x_Mk hp hreg c)
    _ = ∑ v, ∑ a, x v * x a * G v a ^ 2 * ∑ c, x c * Mk W x c a := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = ∑ v, ∑ a, x v * x a * G v a ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
        have : ∑ c, x c * Mk W x c a = 1 := by
          rw [← sum_x_Mk hp hreg a]
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold Mk; rw [Kt_symm]
        rw [this, mul_one]

theorem N2_iter_le (G : X → X → ℝ) (j : ℕ) : N2 x ((Gstep W x)^[j] G) ≤ N2 x G := by
  induction j generalizing G with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (N2_Gstep_le hx hp hreg G)

omit hp hreg in
/-- Cauchy–Schwarz: `⟨P, G⟩² ≤ ‖P‖₂² ‖G‖₂²`. -/
theorem E2_sq_le (G : X → X → ℝ) : E2 W x G ^ 2 ≤ N2 x (Mk W x) * N2 x G := by
  rw [E2_eq]
  unfold N2
  simp_rw [← Fintype.sum_prod_type']
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => ?_)
  · exact mul_nonneg (mul_nonneg (hx _) (hx _)) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (hx _) (hx _)) (sq_nonneg _)
  · exact le_of_eq (by ring)

/-- **Lemma 8.3(3)**: `⟨P, G P^j⟩² ≤ ‖P‖₂² ‖G‖₂²`. -/
theorem E2_iter_sq_le (G : X → X → ℝ) (j : ℕ) :
    E2 W x ((Gstep W x)^[j] G) ^ 2 ≤ N2 x (Mk W x) * N2 x G := by
  refine (E2_sq_le hx _).trans ?_
  have : 0 ≤ N2 x (Mk W x) := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hx v) (hx c)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (N2_iter_le hx hp hreg G j) this

end norms

end

end Papers.turan_poisson_insertion.S8
