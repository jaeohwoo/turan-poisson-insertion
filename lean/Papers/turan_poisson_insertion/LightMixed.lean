/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.LightComb

/-!
# Lemma 4.2, analytic part I: the mixed codegree estimate (4.6)

For a root `v` and two groups `a, b` of `ℓ` labels, let `fl(v, c)` be the indicator that
`c + v` is a light forbidden edge, and let `ν` be the measure
`dν = p⁻² fl(v, a) fl(v, b) dv da db`. We do not normalize: `N0 = p² ν(1)` and
`Ψ'(S) = p² ∫ K_j(S) dν`.

* `N0_ge`: `ν(1) ≥ (P*(light))²`, so `N0 ≥ (9/16) p²` when light edges have Palm
  probability at least `3/4`; `N0_le`: `ν(1) ≤ 1`.
* `Psi_le`: equation (4.6), `∫ K_j(S) dν ≤ (4r)^{-j} h^{r-j}` for every set `S` of
  `2 ≤ j ≤ r` marked positions other than the two prescribed edges.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {ℓ : ℕ} {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

/-! ### Codegrees -/

theorem Kc_nonneg (hx : ∀ i, 0 ≤ x i) (c : X → ℕ) : 0 ≤ Kc ℓ W x c :=
  tint_nonneg x hx fun _ _ => Wi_nonneg _

/-- Integrating `i` labels out of `K_{j+i}` gives `K_j`. -/
theorem tint_Kc {σ : X → ℕ} {i : ℕ} (hσ : len σ + i ≤ ℓ + 1) :
    tint x i (fun c => Kc ℓ W x (σ + c)) = Kc ℓ W x σ := by
  have e1 : tint x i (fun c => Kc ℓ W x (σ + c))
      = tint x i (fun c => tint x (ℓ + 1 - (len σ + i)) (fun d => Wi W (σ + (c + d)))) := by
    refine tint_congr x fun c hc => ?_
    unfold Kc
    rw [len_add, hc]
    simp_rw [add_assoc]
  rw [e1, ← tint_add x i (ℓ + 1 - (len σ + i)) (fun e => Wi W (σ + e))]
  unfold Kc
  congr 1
  omega

/-- `K_1 ≡ p` by regularity. -/
theorem Kc_unit (hreg : Regular ℓ W x) (w : X) : Kc ℓ W x (unit w) = pmass ℓ W x := by
  unfold Kc
  rw [len_unit, Nat.add_sub_cancel, ← regular_tint hreg w]
  simp_rw [add_comm (unit w)]

theorem Kc_len_one (hreg : Regular ℓ W x) {c : X → ℕ} (hc : len c = 1) :
    Kc ℓ W x c = pmass ℓ W x := by
  obtain ⟨y, rfl⟩ := exists_cnt_eq c hc
  have : cnt y = unit (y 0) := by
    funext i
    simp only [cnt, Fin.sum_univ_one, unit, Pi.single_apply]
    by_cases hi : i = y 0
    · simp [hi]
    · simp [hi, Ne.symm hi]
  rw [this, Kc_unit hreg]

/-- A sub-multiset of a light edge, of size `j ∈ [2, ℓ]`, has `K_j ≤ d_j h^{r-j}`. -/
theorem Kc_le_of_light {e c : X → ℕ} (hL : Light ℓ W x h e) (hc : c ≤ e) (h2 : 2 ≤ len c)
    (hl : len c ≤ ℓ) : Kc ℓ W x c ≤ qr ℓ ^ len c * h ^ (ℓ + 1 - len c) := by
  have := hL c hc
  unfold Heavy at this
  push Not at this
  exact this h2 hl

/-! ### The light indicator -/

open Classical in
/-- `fl(v, c)`: the indicator that `c + v` is a light forbidden edge. -/
@[expose] noncomputable def Fl (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) (v : X)
    (c : X → ℕ) : ℝ :=
  if W (c + unit v) ∧ Light ℓ W x h (c + unit v) then 1 else 0

theorem Fl_nonneg (v : X) (c : X → ℕ) : 0 ≤ Fl ℓ W x h v c := by
  unfold Fl; split_ifs <;> norm_num

theorem Fl_le_one (v : X) (c : X → ℕ) : Fl ℓ W x h v c ≤ 1 := by
  unfold Fl; split_ifs <;> norm_num

theorem Fl_le_Wi (v : X) (c : X → ℕ) : Fl ℓ W x h v c ≤ Wi W (c + unit v) := by
  unfold Fl Wi; split_ifs with h1 h2 <;> first | exact absurd h1.1 h2 | norm_num

/-- `F(v) = ∫ fl(v, a) da ≤ p`. -/
theorem tint_Fl_le (hx : ∀ i, 0 ≤ x i) (hreg : Regular ℓ W x) (v : X) :
    tint x ℓ (Fl ℓ W x h v) ≤ pmass ℓ W x := by
  rw [← regular_tint hreg v]
  exact tint_mono x hx fun c _ => Fl_le_Wi v c

theorem tint_Fl_nonneg (hx : ∀ i, 0 ≤ x i) (v : X) : 0 ≤ tint x ℓ (Fl ℓ W x h v) :=
  tint_nonneg x hx fun c _ => Fl_nonneg v c

open Classical in
/-- `∑_v x_v ∫ fl(v, a) da = p P*(light)`. -/
theorem sum_tint_Fl :
    ∑ v, x v * tint x ℓ (Fl ℓ W x h v)
      = tint x (ℓ + 1) (fun e => if W e ∧ Light ℓ W x h e then 1 else 0) := by
  rw [tint_succ]
  rfl

/-- `N0 = p² ν(1) = ∑_v x_v (∫ fl(v, a) da)²`. -/
@[expose] noncomputable def N0 (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) : ℝ :=
  ∑ v, x v * tint x ℓ (Fl ℓ W x h v) ^ 2

theorem N0_le (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (hreg : Regular ℓ W x) :
    N0 ℓ W x h ≤ pmass ℓ W x ^ 2 := by
  unfold N0
  calc ∑ v, x v * tint x ℓ (Fl ℓ W x h v) ^ 2 ≤ ∑ v, x v * pmass ℓ W x ^ 2 := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hx v)
        exact pow_le_pow_left₀ (tint_Fl_nonneg hx v) (tint_Fl_le hx hreg v) 2
    _ = pmass ℓ W x ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Jensen: `ν(1) ≥ P*(light)²`. -/
theorem N0_ge (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    (pmass ℓ W x * Plight ℓ W x h) ^ 2 ≤ N0 ℓ W x h ∨ pmass ℓ W x = 0 := by
  classical
  by_cases hp : pmass ℓ W x = 0
  · exact Or.inr hp
  left
  set F := fun v => tint x ℓ (Fl ℓ W x h v)
  set M := ∑ v, x v * F v
  have hM : M = pmass ℓ W x * Plight ℓ W x h := by
    simp only [M, F]
    rw [sum_tint_Fl]
    unfold Plight
    field_simp
  rw [← hM]
  have h0 : 0 ≤ ∑ v, x v * (F v - M) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hx v) (sq_nonneg _)
  have e : ∑ v, x v * (F v - M) ^ 2 = N0 ℓ W x h - M ^ 2 := by
    unfold N0
    have : ∀ v, x v * (F v - M) ^ 2 = x v * F v ^ 2 - 2 * M * (x v * F v) + M ^ 2 * x v := by
      intro v; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum]
    ring
  linarith

/-! ### The mixed estimate (4.6) -/

/-- `Ψ'(ρ, A, B) = ∑_v x_v ∫∫ fl(v,a) fl(v,b) K(ρ v + a|_A + b|_B) da db`. -/
@[expose] noncomputable def Psi (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) (ρ : Bool)
    (A B : Finset (Fin ℓ)) : ℝ :=
  ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, (∏ k, x (a k)) * (∏ k, x (b k)) *
    (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) *
      Kc ℓ W x ((if ρ then unit v else 0) + cntS a A + cntS b B))

theorem Psi_swap (ρ : Bool) (A B : Finset (Fin ℓ)) : Psi ℓ W x h ρ A B = Psi ℓ W x h ρ B A := by
  unfold Psi
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show (if ρ then unit v else 0) + cntS b B + cntS a A
    = (if ρ then unit v else 0) + cntS a A + cntS b B by abel]
  ring

theorem N0_eq : N0 ℓ W x h = ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
    (∏ k, x (a k)) * (∏ k, x (b k)) * (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b)) := by
  unfold N0
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [sq]
  unfold tint
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem len_ite_unit (ρ : Bool) (v : X) :
    len (if ρ then unit v else (0 : X → ℕ)) = if ρ then 1 else 0 := by
  cases ρ
  · simp [len]
  · simp [len_unit]

omit [Fintype X] in
theorem ite_unit_le (ρ : Bool) (v : X) : (if ρ then unit v else (0 : X → ℕ)) ≤ unit v := by
  cases ρ
  · intro i; simp
  · exact le_rfl

omit [Fintype X] in
theorem sigma_le (ρ : Bool) (v : X) (a : Fin ℓ → X) (A : Finset (Fin ℓ)) :
    (if ρ then unit v else 0) + cntS a A ≤ cnt a + unit v := by
  intro i
  have h1 : (if ρ then unit v else (0 : X → ℕ)) i ≤ unit v i := ite_unit_le ρ v i
  have h2 : cntS a A i ≤ cntS a univ i := cntS_mono a (Finset.subset_univ A) i
  rw [cntS_univ, ← cnt_eq_cntI] at h2
  simp only [Pi.add_apply]
  omega

theorem Psi_le_const (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (hreg : Regular ℓ W x)
    (ρ : Bool) (A B : Finset (Fin ℓ)) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hpt : ∀ v (a b : Fin ℓ → X), Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) *
      Kc ℓ W x ((if ρ then unit v else 0) + cntS a A + cntS b B)
      ≤ Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) * Bd) :
    Psi ℓ W x h ρ A B ≤ pmass ℓ W x ^ 2 * Bd := by
  have h1 : Psi ℓ W x h ρ A B ≤ ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
      (∏ k, x (a k)) * (∏ k, x (b k)) *
        (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) * Bd) := by
    unfold Psi
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hx v)
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_left (hpt v a b) (mul_nonneg
      (Finset.prod_nonneg fun k _ => hx _) (Finset.prod_nonneg fun k _ => hx _))
  have h2 : (∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X,
      (∏ k, x (a k)) * (∏ k, x (b k)) *
        (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) * Bd)) = Bd * N0 ℓ W x h := by
    rw [N0_eq]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 := N0_le (h := h) hx hsum hreg
  rw [h2] at h1
  nlinarith

/-- Case (i) of (4.6): `S` lies inside the prescribed edge `{v} ∪ a`. -/
theorem Psi_le_inside (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (hreg : Regular ℓ W x)
    (hh : 0 < h) (ρ : Bool) (A : Finset (Fin ℓ)) (h2 : 2 ≤ (if ρ then 1 else 0) + A.card)
    (hl : (if ρ then 1 else 0) + A.card ≤ ℓ) :
    Psi ℓ W x h ρ A ∅ ≤ pmass ℓ W x ^ 2 * (qr ℓ ^ ((if ρ then 1 else 0) + A.card)
      * h ^ (ℓ + 1 - ((if ρ then 1 else 0) + A.card))) := by
  set j := (if ρ then 1 else 0) + A.card
  have hB : 0 ≤ qr ℓ ^ j * h ^ (ℓ + 1 - j) := by have := qr_pos (ℓ := ℓ); positivity
  refine Psi_le_const hx hsum hreg ρ A ∅ hB fun v a b => ?_
  by_cases hf : Fl ℓ W x h v (cnt a) = 0
  · simp [hf]
  have hL : Light ℓ W x h (cnt a + unit v) := by
    by_contra hc; unfold Fl at hf; simp [hc] at hf
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Fl_nonneg _ _) (Fl_nonneg _ _))
  rw [cntS_empty, add_zero]
  have hle := sigma_le ρ v a A
  have hlen : len ((if ρ then unit v else 0) + cntS a A) = j := by
    rw [len_add, len_ite_unit, len_cntS]
  have := Kc_le_of_light hL hle (hlen ▸ h2) (hlen ▸ hl)
  rwa [hlen] at this

/-- The marginal bound: for `|c₁| = i ∈ [1, ℓ)`, `∫ fl(v, c₁ + c₂) dc₂ ≤ d_{i+1} h^{ℓ-i}`. -/
theorem tint_Fl_marginal (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) (v : X) {c₁ : X → ℕ} {i : ℕ}
    (hc : len c₁ = i) (hi1 : 1 ≤ i) (hil : i < ℓ) :
    tint x (ℓ - i) (fun c₂ => Fl ℓ W x h v (c₁ + c₂)) ≤ qr ℓ ^ (i + 1) * h ^ (ℓ - i) := by
  classical
  have hB : 0 ≤ qr ℓ ^ (i + 1) * h ^ (ℓ - i) := by have := qr_pos (ℓ := ℓ); positivity
  have hpt : ∀ c₂, Fl ℓ W x h v (c₁ + c₂)
      ≤ (if Heavy ℓ W x h (c₁ + unit v) then 0 else 1) * Wi W (c₁ + unit v + c₂) := by
    intro c₂
    unfold Fl
    split_ifs with h1 h2
    · exfalso
      exact h1.2 (c₁ + unit v) (by intro j; simp only [Pi.add_apply]; omega) h2
    · simp only [one_mul]
      unfold Wi
      rw [show c₁ + unit v + c₂ = c₁ + c₂ + unit v by abel]
      simp [h1.1]
    · simp
    · simp only [one_mul]; exact Wi_nonneg _
  calc tint x (ℓ - i) (fun c₂ => Fl ℓ W x h v (c₁ + c₂))
      ≤ tint x (ℓ - i) (fun c₂ =>
          (if Heavy ℓ W x h (c₁ + unit v) then 0 else 1) * Wi W (c₁ + unit v + c₂)) :=
        tint_mono x hx fun c₂ _ => hpt c₂
    _ = (if Heavy ℓ W x h (c₁ + unit v) then 0 else 1) * Kc ℓ W x (c₁ + unit v) := by
        rw [tint_mul_left]
        unfold Kc
        rw [len_add, len_unit, hc]
        congr 2
        omega
    _ ≤ _ := by
        split_ifs with hH
        · simpa using hB
        · rw [one_mul]
          have hlen : len (c₁ + unit v) = i + 1 := by rw [len_add, len_unit, hc]
          have := hH
          unfold Heavy at this
          push Not at this
          have h3 := this (by omega) (by omega)
          rw [hlen] at h3
          rwa [show ℓ + 1 - (i + 1) = ℓ - i by omega] at h3

theorem inner_split (v : X) (σ : X → ℕ) (B : Finset (Fin ℓ)) :
    ∑ b : Fin ℓ → X, (∏ k, x (b k)) * (Fl ℓ W x h v (cnt b) * Kc ℓ W x (σ + cntS b B))
      = tint x B.card (fun c₁ => tint x (ℓ - B.card) (fun c₂ =>
          Fl ℓ W x h v (c₁ + c₂) * Kc ℓ W x (σ + c₁))) := by
  have hs := tint_split x B (fun c₁ c₂ => Fl ℓ W x h v (c₁ + c₂) * Kc ℓ W x (σ + c₁))
  rw [Fintype.card_fin] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cntS_add_compl, ← cnt_eq_cntI]

theorem inner_bound (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) (v : X) {σ : X → ℕ} {i : ℕ}
    (hσ : len σ + i ≤ ℓ + 1) (hi1 : 1 ≤ i) (hil : i < ℓ) :
    tint x i (fun c₁ => tint x (ℓ - i) (fun c₂ => Fl ℓ W x h v (c₁ + c₂) * Kc ℓ W x (σ + c₁)))
      ≤ qr ℓ ^ (i + 1) * h ^ (ℓ - i) * Kc ℓ W x σ := by
  rw [← tint_Kc (x := x) (W := W) (ℓ := ℓ) hσ, ← tint_mul_left]
  refine tint_mono x hx fun c₁ hc₁ => ?_
  have e3 : tint x (ℓ - i) (fun c₂ => Fl ℓ W x h v (c₁ + c₂) * Kc ℓ W x (σ + c₁))
      = Kc ℓ W x (σ + c₁) * tint x (ℓ - i) (fun c₂ => Fl ℓ W x h v (c₁ + c₂)) := by
    rw [← tint_mul_left]
    refine tint_congr x fun c₂ _ => ?_
    ring
  rw [e3]
  have hm := tint_Fl_marginal (W := W) hx hh v hc₁ hi1 hil
  have hk := Kc_nonneg (ℓ := ℓ) (W := W) hx (σ + c₁)
  have := mul_le_mul_of_nonneg_left hm hk
  linarith

theorem power_bound (hh : 0 < h) (hhp : h ^ ℓ = pmass ℓ W x) {i j' : ℕ} (hi : i < ℓ)
    (hj : j' + i ≤ ℓ + 1) (K : ℝ)
    (hK : (2 ≤ j' ∧ K ≤ qr ℓ ^ j' * h ^ (ℓ + 1 - j')) ∨ (j' = 1 ∧ K = pmass ℓ W x)) :
    qr ℓ ^ (i + 1) * h ^ (ℓ - i) * K
      ≤ pmass ℓ W x * (qr ℓ ^ (j' + i) * h ^ (ℓ + 1 - (j' + i))) := by
  have hq := qr_pos (ℓ := ℓ)
  have hq1 : qr ℓ ≤ 1 := qr_le.trans (by norm_num)
  have hBi : 0 ≤ qr ℓ ^ (i + 1) * h ^ (ℓ - i) := by positivity
  rcases hK with ⟨hj2, hK⟩ | ⟨rfl, rfl⟩
  · have e1 : h ^ (ℓ + 1 - j') = h ^ (ℓ + 1 - (j' + i)) * h ^ i := by
      rw [← pow_add]; congr 1; omega
    have e2 : h ^ (ℓ - i) * h ^ i = h ^ ℓ := by rw [← pow_add]; congr 1; omega
    calc qr ℓ ^ (i + 1) * h ^ (ℓ - i) * K
        ≤ qr ℓ ^ (i + 1) * h ^ (ℓ - i) * (qr ℓ ^ j' * h ^ (ℓ + 1 - j')) :=
          mul_le_mul_of_nonneg_left hK hBi
      _ = qr ℓ * (qr ℓ ^ (j' + i) * ((h ^ (ℓ - i) * h ^ i) * h ^ (ℓ + 1 - (j' + i)))) := by
          rw [e1]; ring
      _ ≤ 1 * (qr ℓ ^ (j' + i) * ((h ^ (ℓ - i) * h ^ i) * h ^ (ℓ + 1 - (j' + i)))) := by
          refine mul_le_mul_of_nonneg_right hq1 ?_
          positivity
      _ = _ := by rw [e2, hhp]; ring
  · rw [show ℓ + 1 - (1 + i) = ℓ - i by omega, add_comm 1 i]
    ring_nf
    exact le_rfl

theorem split_term (hx : ∀ i, 0 ≤ x i) (hreg : Regular ℓ W x) (hh : 0 < h)
    (hhp : h ^ ℓ = pmass ℓ W x) (ρ : Bool) (A B : Finset (Fin ℓ)) (hB1 : 1 ≤ B.card)
    (hBl : B.card < ℓ) (hj1 : 1 ≤ (if ρ then 1 else 0) + A.card)
    (hr : (if ρ then 1 else 0) + A.card + B.card ≤ ℓ + 1) (v : X) (a : Fin ℓ → X) :
    Fl ℓ W x h v (cnt a) * ∑ b : Fin ℓ → X, (∏ k, x (b k)) *
        (Fl ℓ W x h v (cnt b) * Kc ℓ W x ((if ρ then unit v else 0) + cntS a A + cntS b B))
      ≤ Fl ℓ W x h v (cnt a) * (pmass ℓ W x * (qr ℓ ^ ((if ρ then 1 else 0) + A.card + B.card)
          * h ^ (ℓ + 1 - ((if ρ then 1 else 0) + A.card + B.card)))) := by
  by_cases hf : Fl ℓ W x h v (cnt a) = 0
  · simp [hf]
  have hL : Light ℓ W x h (cnt a + unit v) := by
    by_contra hc; unfold Fl at hf; simp [hc] at hf
  refine mul_le_mul_of_nonneg_left ?_ (Fl_nonneg _ _)
  rw [inner_split]
  have hlen : len ((if ρ then unit v else 0) + cntS a A) = (if ρ then 1 else 0) + A.card := by
    rw [len_add, len_ite_unit, len_cntS]
  refine (inner_bound hx hh v (by rw [hlen]; omega) hB1 hBl).trans ?_
  refine power_bound hh hhp hBl (by omega) _ ?_
  by_cases hj2 : 2 ≤ (if ρ then 1 else 0) + A.card
  · left
    refine ⟨hj2, ?_⟩
    have := Kc_le_of_light hL (sigma_le ρ v a A) (hlen ▸ hj2) (by rw [hlen]; omega)
    rwa [hlen] at this
  · right
    have hj : (if ρ then 1 else 0) + A.card = 1 := by omega
    exact ⟨hj, Kc_len_one hreg (hlen.trans hj)⟩

/-- Case (ii) of (4.6): `S` meets the second group in `1 ≤ i < ℓ` positions and has at least
one further position. -/
theorem Psi_le_split (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (hreg : Regular ℓ W x)
    (hh : 0 < h) (hhp : h ^ ℓ = pmass ℓ W x) (ρ : Bool) (A B : Finset (Fin ℓ))
    (hB1 : 1 ≤ B.card) (hBl : B.card < ℓ) (hj1 : 1 ≤ (if ρ then 1 else 0) + A.card)
    (hr : (if ρ then 1 else 0) + A.card + B.card ≤ ℓ + 1) :
    Psi ℓ W x h ρ A B ≤ pmass ℓ W x ^ 2 * (qr ℓ ^ ((if ρ then 1 else 0) + A.card + B.card)
      * h ^ (ℓ + 1 - ((if ρ then 1 else 0) + A.card + B.card))) := by
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = qr ℓ ^ ((if ρ then 1 else 0) + A.card + B.card)
      * h ^ (ℓ + 1 - ((if ρ then 1 else 0) + A.card + B.card)) := ⟨_, rfl⟩
  rw [← hBd]
  have hst := split_term hx hreg hh hhp ρ A B hB1 hBl hj1 hr
  rw [← hBd] at hst
  have hp : 0 ≤ pmass ℓ W x := by rw [← hhp]; positivity
  have hB0 : 0 ≤ Bd := by rw [hBd]; have := qr_pos (ℓ := ℓ); positivity
  unfold Psi
  calc ∑ v, x v * ∑ a : Fin ℓ → X, ∑ b : Fin ℓ → X, (∏ k, x (a k)) * (∏ k, x (b k)) *
        (Fl ℓ W x h v (cnt a) * Fl ℓ W x h v (cnt b) *
          Kc ℓ W x ((if ρ then unit v else 0) + cntS a A + cntS b B))
      = ∑ v, x v * ∑ a : Fin ℓ → X, (∏ k, x (a k)) * (Fl ℓ W x h v (cnt a) *
          ∑ b : Fin ℓ → X, (∏ k, x (b k)) * (Fl ℓ W x h v (cnt b) *
            Kc ℓ W x ((if ρ then unit v else 0) + cntS a A + cntS b B))) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ ∑ v, x v * ∑ a : Fin ℓ → X, (∏ k, x (a k)) *
          (Fl ℓ W x h v (cnt a) * (pmass ℓ W x * Bd)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hx v)
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hst v a)
          (Finset.prod_nonneg fun k _ => hx _)
    _ = pmass ℓ W x * Bd * ∑ v, x v * tint x ℓ (Fl ℓ W x h v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold tint
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ pmass ℓ W x * Bd * ∑ v, x v * pmass ℓ W x := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hB0)
        exact Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (tint_Fl_le hx hreg v) (hx v)
    _ = pmass ℓ W x ^ 2 * Bd := by rw [← Finset.sum_mul, hsum]; ring

/-! ### Equation (4.6) for a set of marked positions -/

theorem eq_Pa_iff (S : Finset (Mk ℓ)) :
    S = Pa ℓ ↔ none ∈ S ∧ grpA S = univ ∧ grpB S = ∅ := by
  constructor
  · rintro rfl; exact ⟨none_mem_Pa, grpA_Pa, grpB_Pa⟩
  · rintro ⟨h0, hA, hB⟩
    ext o
    rcases o with _ | k | k
    · simp [h0, none_mem_Pa]
    · have : k ∈ grpA S := by rw [hA]; exact Finset.mem_univ _
      simp only [grpA, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this, Pa]
    · have : k ∉ grpB S := by rw [hB]; exact Finset.notMem_empty _
      simp only [grpB, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this, Pa]

theorem eq_Pb_iff (S : Finset (Mk ℓ)) :
    S = Pb ℓ ↔ none ∈ S ∧ grpA S = ∅ ∧ grpB S = univ := by
  constructor
  · rintro rfl; exact ⟨none_mem_Pb, grpA_Pb, grpB_Pb⟩
  · rintro ⟨h0, hA, hB⟩
    ext o
    rcases o with _ | k | k
    · simp [h0, none_mem_Pb]
    · have : k ∉ grpA S := by rw [hA]; exact Finset.notMem_empty _
      simp only [grpA, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this, Pb]
    · have : k ∈ grpB S := by rw [hB]; exact Finset.mem_univ _
      simp only [grpB, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this, Pb]

/-- **Equation (4.6)**: for a set `S` of `2 ≤ j ≤ r` marked positions other than the prescribed
edges, `p² ∫ K_j(S) dν ≤ p² (4r)^{-j} h^{r-j}`. -/
theorem Psi_le (hℓ : 2 ≤ ℓ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (hreg : Regular ℓ W x)
    (hh : 0 < h) (hhp : h ^ ℓ = pmass ℓ W x) (S : Finset (Mk ℓ)) (hSa : S ≠ Pa ℓ)
    (hSb : S ≠ Pb ℓ) (h2 : 2 ≤ S.card) (hr : S.card ≤ ℓ + 1) :
    Psi ℓ W x h (decide (none ∈ S)) (grpA S) (grpB S)
      ≤ pmass ℓ W x ^ 2 * (qr ℓ ^ S.card * h ^ (ℓ + 1 - S.card)) := by
  have hcard : S.card = (if decide (none ∈ S) then 1 else 0) + (grpA S).card + (grpB S).card := by
    rw [card_mk S]; simp
  rw [hcard] at h2 hr ⊢
  set ρ := decide (none ∈ S)
  set A := grpA S
  set B := grpB S
  have hρ : (if ρ then 1 else 0) ≤ 1 := by split_ifs <;> norm_num
  have hcA : A.card ≤ ℓ := by simpa using Finset.card_le_univ A
  have hcB : B.card ≤ ℓ := by simpa using Finset.card_le_univ B
  by_cases hB0 : B = ∅
  · have hBc : B.card = 0 := by rw [hB0]; rfl
    rw [hBc, add_zero] at h2 hr ⊢
    rw [hB0]
    by_cases hl : (if ρ then 1 else 0) + A.card ≤ ℓ
    · exact Psi_le_inside hx hsum hreg hh ρ A h2 hl
    · exfalso
      have hρ1 : ρ = true := by by_contra hc; simp [hc] at hl; omega
      have hAc : A.card = ℓ := by rw [hρ1] at hl hr; simp at hl hr; omega
      have hAu : A = univ := by
        rw [← Finset.card_eq_iff_eq_univ]; simpa using hAc
      exact hSa ((eq_Pa_iff S).2 ⟨by simpa [ρ] using hρ1, hAu, hB0⟩)
  by_cases hA0 : A = ∅
  · have hAc : A.card = 0 := by rw [hA0]; rfl
    rw [hAc, add_zero] at h2 hr ⊢
    rw [hA0, Psi_swap]
    by_cases hl : (if ρ then 1 else 0) + B.card ≤ ℓ
    · exact Psi_le_inside hx hsum hreg hh ρ B h2 hl
    · exfalso
      have hρ1 : ρ = true := by by_contra hc; simp [hc] at hl; omega
      have hBc : B.card = ℓ := by rw [hρ1] at hl hr; simp at hl hr; omega
      have hBu : B = univ := by
        rw [← Finset.card_eq_iff_eq_univ]; simpa using hBc
      exact hSb ((eq_Pb_iff S).2 ⟨by simpa [ρ] using hρ1, hA0, hBu⟩)
  have hA1 : 1 ≤ A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA0)
  have hB1 : 1 ≤ B.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hB0)
  by_cases hBl : B.card < ℓ
  · exact Psi_le_split hx hsum hreg hh hhp ρ A B hB1 hBl (by omega) hr
  · have hAl : A.card < ℓ := by omega
    rw [Psi_swap, show (if ρ then 1 else 0) + A.card + B.card
      = (if ρ then 1 else 0) + B.card + A.card by ring]
    exact Psi_le_split hx hsum hreg hh hhp ρ B A hA1 hAl (by omega) (by omega)

end

end Papers.turan_poisson_insertion
