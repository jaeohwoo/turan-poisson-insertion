/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Light

/-!
# Lemma 4.1: a maximal heavy subset forces failures of tuples

Assume the Palm probability of edges that are not light is at least `1/4`. For `0 < t ≤ s_r`
the paper proves `L(t) ≥ 2ℓ t^ℓ / ℓ!`.

Fix `j ∈ [2, ℓ]` and `m = r - j`. For a multiset `c` of `j` labels, `F(c, d)` is the indicator
that `c + d` is a forbidden edge of which `c` is a maximal heavy sub-multiset, and `T_c(n)` sums
`F(c, ·)` over ordered `m`-tuples of distinct positions of the list `n`.

* `partial_bound`: equation (4.4).
* `expect_Tn`, `expect_Tn_sq_le`: the first and second moments of `T_c`, by (3.2).
* `M_le`: the second-moment step, `∫F Z ≤ C K (1 - Z(c)) + K'/4`, which replaces the
  Cauchy-Schwarz step of the paper by the equivalent inequality `T ≤ μ 1(T>0) + T²/(4μ)`.
* `exists_alpha`: the pigeonhole step, `α_j ≥ 1/(4 r^{j+1})` for some `j`.
* `lemma_4_1`: the lemma.
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {X : Type*} [Fintype X] [DecidableEq X]

section defs

variable (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ)

/-- `c` is a maximal heavy sub-multiset of the edge `e`. -/
@[expose] def MaxHeavy (c e : X → ℕ) : Prop :=
  Heavy ℓ W x h c ∧ ∀ d : X → ℕ, d ≠ 0 → c + d ≤ e → len (c + d) ≤ ℓ → ¬ Heavy ℓ W x h (c + d)

open Classical in
/-- `F(c, d)`: `c + d` is forbidden and `c` is a maximal heavy sub-multiset of it. -/
@[expose] noncomputable def Fh (c d : X → ℕ) : ℝ :=
  if W (c + d) ∧ MaxHeavy ℓ W x h c (c + d) then 1 else 0

/-- `T_c(n)`: the sum of `F(c, ·)` over ordered `m`-tuples of distinct positions of `n`. -/
@[expose] noncomputable def Tn (m : ℕ) (c n : X → ℕ) : ℝ :=
  ∑ b : Fin m → X, (descProd n (cnt b) : ℝ) * Fh ℓ W x h c (cnt b)

end defs

variable {ℓ : ℕ} {W : (X → ℕ) → Prop} {x : X → ℝ} {h : ℝ}

theorem Fh_nonneg (c d : X → ℕ) : 0 ≤ Fh ℓ W x h c d := by
  unfold Fh; split_ifs <;> norm_num

theorem Fh_le_one (c d : X → ℕ) : Fh ℓ W x h c d ≤ 1 := by
  unfold Fh; split_ifs <;> norm_num

theorem Fh_le_Wi (c d : X → ℕ) : Fh ℓ W x h c d ≤ Wi W (c + d) := by
  unfold Fh Wi; split_ifs with h1 h2 <;> first | exact absurd h1.1 h2 | norm_num

theorem Fh_ne_zero {c d : X → ℕ} (hF : Fh ℓ W x h c d ≠ 0) :
    W (c + d) ∧ MaxHeavy ℓ W x h c (c + d) := by
  by_contra hc; unfold Fh at hF; simp [hc] at hF

theorem Tn_nonneg (m : ℕ) (c n : X → ℕ) : 0 ≤ Tn ℓ W x h m c n :=
  Finset.sum_nonneg fun b _ => mul_nonneg (by positivity) (Fh_nonneg _ _)

/-- `K'(c) ≤ K_j(c)`. -/
theorem tint_Fh_le_Kc (hx : ∀ i, 0 ≤ x i) {c : X → ℕ} {j m : ℕ} (hjm : j + m = ℓ + 1)
    (hc : len c = j) : tint x m (Fh ℓ W x h c) ≤ Kc ℓ W x c := by
  unfold Kc
  rw [hc, show ℓ + 1 - j = m by omega]
  exact tint_mono x hx fun d _ => Fh_le_Wi c d

/-- **Equation (4.4)**: if `F(c, d) ≠ 0` and `u ≤ d` has `1 ≤ |u|` and `j + |u| ≤ ℓ`, then
`∫ F(c, u + w) dw ≤ d_{j+|u|} h^{r-j-|u|} ≤ h^{r-j-|u|}`. -/
theorem partial_bound (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) {c d u : X → ℕ}
    (hF : Fh ℓ W x h c d ≠ 0) (hu : u ≤ d) (hi1 : 1 ≤ len u) (hjl : len c + len u ≤ ℓ) :
    tint x (ℓ + 1 - (len c + len u)) (fun w => Fh ℓ W x h c (u + w))
      ≤ h ^ (ℓ + 1 - (len c + len u)) := by
  have hmax := (Fh_ne_zero hF).2
  have hu0 : u ≠ 0 := by
    rintro rfl
    have : len (0 : X → ℕ) = 0 := (len_eq_zero_iff 0).2 rfl
    omega
  have hle : c + u ≤ c + d := fun i => by
    have h1 : u i ≤ d i := hu i
    simp only [Pi.add_apply]; omega
  have hlen : len (c + u) = len c + len u := len_add c u
  have hnh := hmax.2 u hu0 hle (by omega)
  have h2 : 2 ≤ len c := hmax.1.1
  have hK : Kc ℓ W x (c + u) ≤ qr ℓ ^ len (c + u) * h ^ (ℓ + 1 - len (c + u)) := by
    unfold Heavy at hnh
    push Not at hnh
    exact hnh (by omega) (by omega)
  rw [hlen] at hK
  have hq1 : qr ℓ ^ (len c + len u) ≤ 1 :=
    pow_le_one₀ qr_pos.le (qr_le.trans (by norm_num))
  calc tint x (ℓ + 1 - (len c + len u)) (fun w => Fh ℓ W x h c (u + w))
      ≤ tint x (ℓ + 1 - (len c + len u)) (fun w => Wi W (c + u + w)) :=
        tint_mono x hx fun w _ => by rw [add_assoc]; exact Fh_le_Wi c (u + w)
    _ = Kc ℓ W x (c + u) := by unfold Kc; rw [hlen]
    _ ≤ qr ℓ ^ (len c + len u) * h ^ (ℓ + 1 - (len c + len u)) := hK
    _ ≤ 1 * h ^ (ℓ + 1 - (len c + len u)) :=
        mul_le_mul_of_nonneg_right hq1 (by positivity)
    _ = _ := one_mul _

theorem descFactorial_le_factorial (m i : ℕ) : m.descFactorial i ≤ m.factorial := by
  rcases le_or_gt i m with hi | hi
  · rw [← Nat.factorial_mul_descFactorial hi]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  · rw [(Nat.descFactorial_eq_zero_iff_lt).2 hi]; exact Nat.zero_le _

/-- The coefficient of an empty identification. -/
theorem inner_empty {m : ℕ} (c d : X → ℕ) :
    ∑ b : Fin m → X, (descProd d (cntS b ∅) : ℝ) * (∏ k ∈ (∅ : Finset (Fin m))ᶜ, x (b k)) *
      Fh ℓ W x h c (cnt b) = tint x m (Fh ℓ W x h c) := by
  unfold tint
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cntS_empty, descProd_zero, Finset.compl_empty]
  push_cast
  ring

/-- The coefficient of an identification of `|J| ≥ 1` positions. -/
theorem inner_ne (hx : ∀ i, 0 ≤ x i) (hh : 0 < h) {m j : ℕ} (hjm : j + m = ℓ + 1)
    {c d : X → ℕ} (hc : len c = j) (hd : len d = m) (hF : Fh ℓ W x h c d ≠ 0)
    {J : Finset (Fin m)} (hJ : J ≠ ∅) :
    ∑ b : Fin m → X, (descProd d (cntS b J) : ℝ) * (∏ k ∈ Jᶜ, x (b k)) *
      Fh ℓ W x h c (cnt b) ≤ m.factorial * h ^ (m - J.card) := by
  have hJ1 : 1 ≤ J.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ)
  have hJm : J.card ≤ m := by simpa using Finset.card_le_univ J
  have e1 : ∀ b : Fin m → X, (descProd d (cntS b J) : ℝ) * (∏ k ∈ Jᶜ, x (b k)) *
      Fh ℓ W x h c (cnt b)
      = (descProd d (cntI (fun k : {k // k ∈ J} => b k)) : ℝ) *
          ((∏ k : {k // k ∉ J}, x (b k)) * Fh ℓ W x h c
            (cntI (fun k : {k // k ∈ J} => b k) + cntI (fun k : {k // k ∉ J} => b k))) := by
    intro b
    rw [prod_compl_subtype_eq J (fun k => x (b k)), cnt_eq_cntI, ← cntS_add_compl b J,
      cntS_subtype b J, cntS_compl_subtype b J]
    ring
  rw [Finset.sum_congr rfl fun b _ => e1 b, sum_split J (fun (b₁ : {k // k ∈ J} → X)
    (b₂ : {k // k ∉ J} → X) =>
      (descProd d (cntI b₁) : ℝ) * ((∏ k, x (b₂ k)) * Fh ℓ W x h c (cntI b₁ + cntI b₂)))]
  have e2 : ∀ b₁ : {k // k ∈ J} → X,
      ∑ b₂ : {k // k ∉ J} → X, (descProd d (cntI b₁) : ℝ) *
        ((∏ k, x (b₂ k)) * Fh ℓ W x h c (cntI b₁ + cntI b₂))
      = (descProd d (cntI b₁) : ℝ) * tint x (m - J.card) (fun w => Fh ℓ W x h c (cntI b₁ + w)) := by
    intro b₁
    rw [← Finset.mul_sum, sum_reindex x (fun w => Fh ℓ W x h c (cntI b₁ + w)),
      card_subtype_not_mem, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun b₁ _ => e2 b₁]
  have hpt : ∀ b₁ : {k // k ∈ J} → X,
      (descProd d (cntI b₁) : ℝ) * tint x (m - J.card) (fun w => Fh ℓ W x h c (cntI b₁ + w))
        ≤ (descProd d (cntI b₁) : ℝ) * h ^ (m - J.card) := by
    intro b₁
    by_cases h0 : descProd d (cntI b₁) = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hu : cntI b₁ ≤ d := descProd_ne_zero.1 h0
    have hlu : len (cntI b₁) = J.card := by rw [len_cntI, Fintype.card_coe]
    rcases lt_or_eq_of_le hJm with hlt | heq
    · have := partial_bound hx hh hF hu (by omega) (by omega)
      rwa [hlu, hc, show ℓ + 1 - (j + J.card) = m - J.card by omega] at this
    · rw [heq, Nat.sub_self, tint_zero, pow_zero, add_zero]
      exact Fh_le_one _ _
  refine (Finset.sum_le_sum fun b₁ _ => hpt b₁).trans ?_
  rw [← Finset.sum_mul]
  have hs : ∑ b₁ : {k // k ∈ J} → X, (descProd d (cntI b₁) : ℝ)
      = (m.descFactorial J.card : ℝ) := by
    rw [← Nat.cast_sum, sum_descProd_cntI, hd, Fintype.card_coe]
  rw [hs]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast descFactorial_le_factorial m J.card

/-! ### Moments of `T_c` -/

section moments

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i) (hh : 0 < h)
  {t : ℝ} (ht : 0 < t)

include hdiag in
/-- `E[(n)_d] = z^{|d|} x^d Z_t(d)`, the case `G ≡ 1` of (3.2). -/
theorem expect_dp (d : X → ℕ) :
    expect (lists ℓ W) x (t / h) (fun n => (descProd n d : ℝ))
      = (t / h) ^ len d * (∏ i, x i ^ d i) * ZF ℓ W x h t d := by
  have := expect_descProd (S := lists ℓ W) (x := x) (lists_down_add hdiag) (t / h) d
    (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  exact this

include hdiag hx hh ht in
theorem expect_dp_le (d : X → ℕ) :
    expect (lists ℓ W) x (t / h) (fun n => (descProd n d : ℝ))
      ≤ (t / h) ^ len d * (∏ i, x i ^ d i) := by
  rw [expect_dp hdiag]
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  have hp : 0 ≤ ∏ i, x i ^ d i := Finset.prod_nonneg fun i _ => pow_nonneg (hx i).le _
  calc (t / h) ^ len d * (∏ i, x i ^ d i) * ZF ℓ W x h t d
      ≤ (t / h) ^ len d * (∏ i, x i ^ d i) * 1 :=
        mul_le_mul_of_nonneg_left (ZF_le_one hdiag hx hh ht d) (by positivity)
    _ = _ := mul_one _

include hdiag in
/-- **First moment**: `E[T_c] = z^m ∫ F(c, d) Z_t(d) dd`. -/
theorem expect_Tn (m : ℕ) (c : X → ℕ) :
    expect (lists ℓ W) x (t / h) (Tn ℓ W x h m c)
      = (t / h) ^ m * tint x m (fun d => Fh ℓ W x h c d * ZF ℓ W x h t d) := by
  unfold Tn
  rw [expect_sum]
  unfold tint
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : expect (lists ℓ W) x (t / h)
      (fun n => (descProd n (cnt b) : ℝ) * Fh ℓ W x h c (cnt b))
      = Fh ℓ W x h c (cnt b) * expect (lists ℓ W) x (t / h)
          (fun n => (descProd n (cnt b) : ℝ)) := by
    rw [← expect_mul_left]
    refine expect_congr fun n _ => ?_
    ring
  rw [e, expect_dp hdiag, len_cnt, prod_pow_cnt]
  ring

include hdiag hx hh ht in
/-- The shift step: `E[(n)_d T_c(n)] ≤ z^{|d|} x^d E[T_c(n + d)]`. -/
theorem expect_dp_Tn_le (m : ℕ) (c d : X → ℕ) :
    expect (lists ℓ W) x (t / h) (fun n => (descProd n d : ℝ) * Tn ℓ W x h m c n)
      ≤ (t / h) ^ len d * (∏ i, x i ^ d i) *
          expect (lists ℓ W) x (t / h) (fun n => Tn ℓ W x h m c (n + d)) := by
  have hZ := partition_lists_pos hdiag hx hh ht
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have e1 : expect (lists ℓ W) x (t / h) (fun n => (descProd n d : ℝ) * Tn ℓ W x h m c n)
      = expect (lists ℓ W) x (t / h)
          (fun n => (descProd n d : ℝ) * Tn ℓ W x h m c (n - d + d)) := by
    refine expect_congr fun n _ => ?_
    by_cases hd : d ≤ n
    · rw [tsub_add_cancel_of_le hd]
    · simp [descProd_eq_zero hd]
  rw [e1, expect_descProd (lists_down_add hdiag) (t / h) d
    (fun n' => Tn ℓ W x h m c (n' + d))]
  have hp : 0 ≤ ∏ i, x i ^ d i := Finset.prod_nonneg fun i _ => pow_nonneg (hx0 i) _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact expect_mono hz hx0 hZ fun n _ => by
    split_ifs
    · exact le_rfl
    · exact Tn_nonneg m c _

theorem sum_powerset_pow (m : ℕ) (t : ℝ) :
    ∑ J ∈ (univ : Finset (Fin m)).powerset, t ^ (m - J.card) = (1 + t) ^ m := by
  rw [Finset.sum_powerset_apply_card (fun i => t ^ (m - i)), Finset.card_univ,
    Fintype.card_fin, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, one_pow, one_mul, mul_comm]

include hdiag hx hh ht in
/-- After the shift: `E[T_c(n + d)] ≤ z^m K'(c) + m! (1 + t)^m` when `F(c, d) ≠ 0`. -/
theorem expect_Tn_shift_le {m j : ℕ} (hjm : j + m = ℓ + 1) {c d : X → ℕ} (hc : len c = j)
    (hd : len d = m) (hF : Fh ℓ W x h c d ≠ 0) :
    expect (lists ℓ W) x (t / h) (fun n => Tn ℓ W x h m c (n + d))
      ≤ (t / h) ^ m * tint x m (Fh ℓ W x h c) + m.factorial * (1 + t) ^ m := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  set z := t / h with hzdef
  have e1 : ∀ n, Tn ℓ W x h m c (n + d)
      = ∑ b : Fin m → X, ∑ J ∈ (univ : Finset (Fin m)).powerset,
          ((descProd d (cntS b J) : ℝ) * Fh ℓ W x h c (cnt b)) *
            (descProd n (cntS b (univ \ J)) : ℝ) := by
    intro n
    unfold Tn
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show descProd (n + d) (cnt b) = descProd (n + d) (cntS b univ) from rfl,
      descProd_add_cntS n d b univ]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  rw [show (fun n => Tn ℓ W x h m c (n + d)) = fun n => ∑ b : Fin m → X,
      ∑ J ∈ (univ : Finset (Fin m)).powerset,
        ((descProd d (cntS b J) : ℝ) * Fh ℓ W x h c (cnt b)) *
          (descProd n (cntS b (univ \ J)) : ℝ) from funext e1]
  rw [expect_sum]
  calc ∑ b : Fin m → X, expect (lists ℓ W) x z (fun n =>
        ∑ J ∈ (univ : Finset (Fin m)).powerset,
          ((descProd d (cntS b J) : ℝ) * Fh ℓ W x h c (cnt b)) *
            (descProd n (cntS b (univ \ J)) : ℝ))
      ≤ ∑ b : Fin m → X, ∑ J ∈ (univ : Finset (Fin m)).powerset,
          z ^ (m - J.card) * ((descProd d (cntS b J) : ℝ) * (∏ k ∈ Jᶜ, x (b k)) *
            Fh ℓ W x h c (cnt b)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [expect_sum]
        refine Finset.sum_le_sum fun J _ => ?_
        rw [expect_mul_left]
        have hb := expect_dp_le hdiag hx hh ht (cntS b (univ \ J))
        rw [len_cntS, prod_pow_cntS, Finset.card_univ_sdiff, Fintype.card_fin,
          ← Finset.compl_eq_univ_sdiff] at hb
        have h0 : 0 ≤ (descProd d (cntS b J) : ℝ) * Fh ℓ W x h c (cnt b) :=
          mul_nonneg (by positivity) (Fh_nonneg _ _)
        calc (descProd d (cntS b J) : ℝ) * Fh ℓ W x h c (cnt b) *
              expect (lists ℓ W) x z (fun n => (descProd n (cntS b (univ \ J)) : ℝ))
            ≤ (descProd d (cntS b J) : ℝ) * Fh ℓ W x h c (cnt b) *
                (z ^ (m - J.card) * ∏ k ∈ Jᶜ, x (b k)) :=
              mul_le_mul_of_nonneg_left hb h0
          _ = _ := by ring
    _ = ∑ J ∈ (univ : Finset (Fin m)).powerset, z ^ (m - J.card) *
          ∑ b : Fin m → X, (descProd d (cntS b J) : ℝ) * (∏ k ∈ Jᶜ, x (b k)) *
            Fh ℓ W x h c (cnt b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ J ∈ (univ : Finset (Fin m)).powerset,
          ((if J = ∅ then z ^ m * tint x m (Fh ℓ W x h c) else 0) +
            m.factorial * t ^ (m - J.card)) := by
        refine Finset.sum_le_sum fun J _ => ?_
        by_cases hJ : J = ∅
        · subst hJ
          rw [inner_empty, Finset.card_empty, Nat.sub_zero]
          simp only [↓reduceIte]
          have : (0 : ℝ) ≤ m.factorial * t ^ m := by positivity
          linarith
        · simp only [hJ, ↓reduceIte, zero_add]
          have hi := inner_ne hx0 hh hjm hc hd hF hJ
          calc z ^ (m - J.card) * ∑ b : Fin m → X, (descProd d (cntS b J) : ℝ) *
                (∏ k ∈ Jᶜ, x (b k)) * Fh ℓ W x h c (cnt b)
              ≤ z ^ (m - J.card) * (m.factorial * h ^ (m - J.card)) :=
                mul_le_mul_of_nonneg_left hi (pow_nonneg hz _)
            _ = m.factorial * t ^ (m - J.card) := by
                rw [hzdef, div_pow]
                field_simp
    _ = z ^ m * tint x m (Fh ℓ W x h c) + m.factorial * (1 + t) ^ m := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ (∅ : Finset (Fin m)),
          ← Finset.mul_sum, sum_powerset_pow]
        simp

include hdiag hx hh ht in
/-- **Second moment**: `E[T_c²] ≤ z^m K'(c) (z^m K'(c) + m! (1 + t)^m)`. -/
theorem expect_Tn_sq_le {m j : ℕ} (hjm : j + m = ℓ + 1) {c : X → ℕ} (hc : len c = j) :
    expect (lists ℓ W) x (t / h) (fun n => Tn ℓ W x h m c n ^ 2)
      ≤ (t / h) ^ m * tint x m (Fh ℓ W x h c) *
          ((t / h) ^ m * tint x m (Fh ℓ W x h c) + m.factorial * (1 + t) ^ m) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hz : 0 ≤ t / h := (div_pos ht hh).le
  set B := (t / h) ^ m * tint x m (Fh ℓ W x h c) + m.factorial * (1 + t) ^ m with hB
  have e1 : ∀ n, Tn ℓ W x h m c n ^ 2 = ∑ b : Fin m → X, Fh ℓ W x h c (cnt b) *
      ((descProd n (cnt b) : ℝ) * Tn ℓ W x h m c n) := by
    intro n
    have e : Tn ℓ W x h m c n * Tn ℓ W x h m c n
        = (∑ b : Fin m → X, (descProd n (cnt b) : ℝ) * Fh ℓ W x h c (cnt b)) *
          Tn ℓ W x h m c n := rfl
    rw [sq, e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [show (fun n => Tn ℓ W x h m c n ^ 2) = fun n => ∑ b : Fin m → X, Fh ℓ W x h c (cnt b) *
      ((descProd n (cnt b) : ℝ) * Tn ℓ W x h m c n) from funext e1, expect_sum]
  calc ∑ b : Fin m → X, expect (lists ℓ W) x (t / h) (fun n => Fh ℓ W x h c (cnt b) *
        ((descProd n (cnt b) : ℝ) * Tn ℓ W x h m c n))
      ≤ ∑ b : Fin m → X, (t / h) ^ m * B * ((∏ k, x (b k)) * Fh ℓ W x h c (cnt b)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [expect_mul_left]
        by_cases hF : Fh ℓ W x h c (cnt b) = 0
        · simp [hF]
        have h1 := expect_dp_Tn_le hdiag hx hh ht m c (cnt b)
        have h2 := expect_Tn_shift_le hdiag hx hh ht hjm hc (len_cnt b) hF
        rw [len_cnt, prod_pow_cnt] at h1
        have hp : 0 ≤ ∏ k, x (b k) := Finset.prod_nonneg fun k _ => hx0 _
        have h3 : (t / h) ^ m * (∏ k, x (b k)) *
            expect (lists ℓ W) x (t / h) (fun n => Tn ℓ W x h m c (n + cnt b))
            ≤ (t / h) ^ m * (∏ k, x (b k)) * B :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (Fh_nonneg (ℓ := ℓ) (W := W)
          (x := x) (h := h) c (cnt b))
        calc Fh ℓ W x h c (cnt b) * expect (lists ℓ W) x (t / h)
              (fun n => (descProd n (cnt b) : ℝ) * Tn ℓ W x h m c n)
            ≤ Fh ℓ W x h c (cnt b) * ((t / h) ^ m * (∏ k, x (b k)) * B) := h4
          _ = _ := by ring
    _ = (t / h) ^ m * tint x m (Fh ℓ W x h c) * B := by
        rw [← Finset.mul_sum]
        unfold tint
        ring

end moments

/-! ### The second-moment step -/

/-- `(1 + t)^m ≤ e^{mt} < 3` for `t ≤ s_r` and `m ≤ ℓ`. -/
theorem one_add_pow_le_three {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ sr ℓ) {m : ℕ} (hm : m ≤ ℓ) :
    (1 + t) ^ m ≤ 3 := by
  have hq := qr_pos (ℓ := ℓ)
  have hq1 : qr ℓ ≤ 1 := qr_le.trans (by norm_num)
  have hmt : (m : ℝ) * t ≤ 1 := by
    have h1 : t ≤ qr ℓ := hts.trans (pow_le_of_le_one hq.le hq1 (by norm_num))
    have h2 : (m : ℝ) ≤ ℓ := by exact_mod_cast hm
    have h3 : (ℓ : ℝ) * qr ℓ ≤ 1 := by
      unfold qr
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    calc (m : ℝ) * t ≤ ℓ * qr ℓ := mul_le_mul h2 h1 ht (by positivity)
      _ ≤ 1 := h3
  calc (1 + t) ^ m ≤ (Real.exp t) ^ m := by
        refine pow_le_pow_left₀ (by linarith) ?_ m
        linarith [Real.add_one_le_exp t]
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hmt
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

section second

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i) (hh : 0 < h)
  {t : ℝ} (ht : 0 < t)

include hdiag in
/-- If `c` can be inserted into `n`, then `T_c(n) = 0`. -/
theorem Tn_eq_zero {m j : ℕ} (hjm : j + m = ℓ + 1) {c n : X → ℕ} (hc : len c = j)
    (hn : n + c ∈ lists ℓ W) : Tn ℓ W x h m c n = 0 := by
  unfold Tn
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h0 : descProd n (cnt b) = 0
  · simp [h0]
  by_cases hF : Fh ℓ W x h c (cnt b) = 0
  · simp [hF]
  exfalso
  have hle : cnt b ≤ n := descProd_ne_zero.1 h0
  have hW := (Fh_ne_zero hF).1
  rw [mem_lists hdiag] at hn
  refine hn (c + cnt b) (fun i => ?_) ?_ hW
  · have : cnt b i ≤ n i := hle i
    simp only [Pi.add_apply]; omega
  · rw [len_add, len_cnt, hc, hjm]

/-- `T ≤ μ 1(T > 0) + T² / (4μ)`. -/
theorem le_mu_add {T μ : ℝ} (hμ : 0 < μ) : T ≤ μ + T ^ 2 / (4 * μ) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (T - 2 * μ)]

/-- The constant `C = 1 + 3 m! / (d_j t^m)`. -/
@[expose] noncomputable def Cst (ℓ m j : ℕ) (t : ℝ) : ℝ :=
  1 + 3 * m.factorial / (qr ℓ ^ j * t ^ m)

theorem Cst_pos (m j : ℕ) {t : ℝ} (ht : 0 < t) : 0 < Cst ℓ m j t := by
  unfold Cst
  have := qr_pos (ℓ := ℓ)
  positivity

include hdiag hx hh ht in
/-- **The second-moment step**: `∫ F(c, d) Z_t(d) dd ≤ C K(c) (1 - Z_t(c)) + K'(c) / 4`. -/
theorem M_le (hts : t ≤ sr ℓ) {m j : ℕ} (hjm : j + m = ℓ + 1) (hmℓ : m ≤ ℓ) {c : X → ℕ}
    (hc : len c = j) :
    tint x m (fun d => Fh ℓ W x h c d * ZF ℓ W x h t d)
      ≤ Cst ℓ m j t * Kc ℓ W x c * (1 - ZF ℓ W x h t c) + tint x m (Fh ℓ W x h c) / 4 := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hz : 0 < t / h := div_pos ht hh
  have hZ := partition_lists_pos hdiag hx hh ht
  set Kp := tint x m (Fh ℓ W x h c) with hKp
  set M := tint x m (fun d => Fh ℓ W x h c d * ZF ℓ W x h t d) with hM
  have hKp0 : 0 ≤ Kp := tint_nonneg x hx0 fun d _ => Fh_nonneg c d
  have hMKp : M ≤ Kp := tint_mono x hx0 fun d _ => by
    have h1 := ZF_le_one hdiag hx hh ht d
    have h2 := Fh_nonneg (ℓ := ℓ) (W := W) (x := x) (h := h) c d
    nlinarith
  have hZc0 : 0 ≤ 1 - ZF ℓ W x h t c := by linarith [ZF_le_one hdiag hx hh ht c]
  have hKc0 : 0 ≤ Kc ℓ W x c := Kc_nonneg hx0 c
  have hC := Cst_pos (ℓ := ℓ) m j ht
  have hrhs : 0 ≤ Cst ℓ m j t * Kc ℓ W x c * (1 - ZF ℓ W x h t c) := by positivity
  by_cases hK0 : Kp = 0
  · rw [hK0] at hMKp ⊢; linarith
  -- `c` is heavy.
  have hex : ∃ d, Fh ℓ W x h c d ≠ 0 := by
    by_contra hc'
    push Not at hc'
    apply hK0
    rw [hKp]
    unfold tint
    simp [hc']
  obtain ⟨d, hd⟩ := hex
  have hH := (Fh_ne_zero hd).2.1
  have hKc : qr ℓ ^ j * h ^ m < Kc ℓ W x c := by
    have := hH.2.2
    rwa [hc, show ℓ + 1 - j = m by omega] at this
  have hq := qr_pos (ℓ := ℓ)
  set z := t / h with hzdef
  have hzh : z ^ m * h ^ m = t ^ m := by rw [hzdef, div_pow]; field_simp
  set μ := z ^ m * Cst ℓ m j t * Kc ℓ W x c with hμ
  have hKcpos : 0 < Kc ℓ W x c := lt_of_le_of_lt (by positivity) hKc
  have hμ0 : 0 < μ := by positivity
  -- Pointwise and in expectation: `T ≤ μ 1(c not insertable) + T²/(4μ)`.
  have hpt : ∀ n ∈ lists ℓ W, Tn ℓ W x h m c n
      ≤ μ * 1 + (-μ) * (if n + c ∈ lists ℓ W then 1 else 0)
        + (1 / (4 * μ)) * Tn ℓ W x h m c n ^ 2 := by
    intro n _
    by_cases hn : n + c ∈ lists ℓ W
    · rw [Tn_eq_zero hdiag hjm hc hn]
      simp [hn]
    · simp only [hn, ↓reduceIte, mul_zero, add_zero, mul_one]
      have := le_mu_add (T := Tn ℓ W x h m c n) hμ0
      rw [div_eq_mul_one_div, mul_comm] at this
      linarith
  have hE := expect_mono hz.le hx0 hZ hpt
  rw [expect_comb, expect_const _ hZ.ne', expect_Tn hdiag] at hE
  change z ^ m * M ≤ μ * 1 + -μ * ZF ℓ W x h t c + 1 / (4 * μ) *
    expect (lists ℓ W) x z (fun n => Tn ℓ W x h m c n ^ 2) at hE
  have h2 := expect_Tn_sq_le hdiag hx hh ht hjm hc (m := m) (c := c)
  rw [← hzdef, ← hKp] at h2
  -- `z^m K' + m!(1+t)^m ≤ μ`.
  have h3 : (1 + t) ^ m ≤ 3 := one_add_pow_le_three ht.le hts hmℓ
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have hB : z ^ m * Kp + m.factorial * (1 + t) ^ m ≤ μ := by
    have hQ : qr ℓ ^ j * t ^ m ≤ z ^ m * Kc ℓ W x c := by
      rw [← hzh]
      have := mul_le_mul_of_nonneg_left hKc.le (pow_nonneg hz.le m)
      nlinarith
    have hQpos : 0 < qr ℓ ^ j * t ^ m := by positivity
    have h4 : (m.factorial : ℝ) * 3 ≤ z ^ m * Kc ℓ W x c * (3 * m.factorial /
        (qr ℓ ^ j * t ^ m)) := by
      rw [mul_div_assoc', le_div_iff₀ hQpos]
      nlinarith
    have h5 : z ^ m * Kp ≤ z ^ m * Kc ℓ W x c :=
      mul_le_mul_of_nonneg_left
        (hKp ▸ tint_Fh_le_Kc hx0 hjm hc) (pow_nonneg hz.le m)
    rw [hμ]
    unfold Cst
    nlinarith
  have h6 : 1 / (4 * μ) * expect (lists ℓ W) x z (fun n => Tn ℓ W x h m c n ^ 2)
      ≤ z ^ m * Kp / 4 := by
    have h7 : expect (lists ℓ W) x z (fun n => Tn ℓ W x h m c n ^ 2) ≤ z ^ m * Kp * μ :=
      h2.trans (mul_le_mul_of_nonneg_left hB (by positivity))
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hfin : z ^ m * M ≤ z ^ m * (Cst ℓ m j t * Kc ℓ W x c * (1 - ZF ℓ W x h t c) + Kp / 4) := by
    have : μ * 1 + -μ * ZF ℓ W x h t c = z ^ m * (Cst ℓ m j t * Kc ℓ W x c *
        (1 - ZF ℓ W x h t c)) := by rw [hμ]; ring
    nlinarith
  exact le_of_mul_le_mul_left hfin (by positivity)

end second

/-! ### Averaging over `c` -/

/-- `α_j p = ∫∫ F(c, d) dc dd`: the Palm mass of edges whose first `j` coordinates form a maximal
heavy subset. -/
@[expose] noncomputable def Aj (ℓ : ℕ) (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  tint x j (fun c => tint x (ℓ + 1 - j) (Fh ℓ W x h c))

section average

variable (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i) (hh : 0 < h)
  (hhp : h ^ ℓ = pmass ℓ W x) {t : ℝ} (ht : 0 < t)

include hdiag hx hh hhp ht in
/-- Averaging `M_le` over `c`: `(3/4) α_j p ≤ (C + 1) p L(t)`. -/
theorem alpha_ineq (hts : t ≤ sr ℓ) {m j : ℕ} (hjm : j + m = ℓ + 1) (hj2 : 2 ≤ j)
    (hm1 : 1 ≤ m) :
    3 / 4 * Aj ℓ W x h j ≤ (Cst ℓ m j t + 1) * pmass ℓ W x * LF ℓ W x h t := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hp : 0 < pmass ℓ W x := hhp ▸ pow_pos hh ℓ
  have hmj : ℓ + 1 - j = m := by omega
  have hjm' : ℓ + 1 - m = j := by omega
  have hC := Cst_pos (ℓ := ℓ) m j ht
  set M := tint x j (fun c => tint x m (fun d => Fh ℓ W x h c d * ZF ℓ W x h t d)) with hM
  have hA : Aj ℓ W x h j = tint x j (fun c => tint x m (Fh ℓ W x h c)) := by
    unfold Aj; rw [hmj]
  -- Upper bound.
  have hLj : tint x j (fun c => Kc ℓ W x c * (1 - ZF ℓ W x h t c))
      = pmass ℓ W x * LFk ℓ W x h j t := by
    unfold LFk
    rw [mul_div_cancel₀ _ hp.ne']
    refine tint_congr x fun c hc => ?_
    unfold Kc
    rw [hc]
  have hup : M ≤ Cst ℓ m j t * (pmass ℓ W x * LFk ℓ W x h j t) + Aj ℓ W x h j / 4 := by
    calc M ≤ tint x j (fun c => Cst ℓ m j t * (Kc ℓ W x c * (1 - ZF ℓ W x h t c))
          + (1 / 4) * tint x m (Fh ℓ W x h c)) :=
          tint_mono x hx0 fun c hc => by
            have := M_le hdiag hx hh ht hts hjm (by omega) hc
            linarith
      _ = Cst ℓ m j t * (pmass ℓ W x * LFk ℓ W x h j t) + Aj ℓ W x h j / 4 := by
          rw [tint_add_fun, tint_mul_left, tint_mul_left, hLj, hA]
          ring
  -- Lower bound.
  have hlow : Aj ℓ W x h j - pmass ℓ W x * LFk ℓ W x h m t ≤ M := by
    have e1 : Aj ℓ W x h j - M = tint x j (fun c => tint x m (fun d =>
        Fh ℓ W x h c d * (1 - ZF ℓ W x h t d))) := by
      rw [hA, hM, ← tint_sub_fun]
      refine tint_congr x fun c _ => ?_
      rw [← tint_sub_fun]
      refine tint_congr x fun d _ => ?_
      ring
    have e2 : pmass ℓ W x * LFk ℓ W x h m t = tint x j (fun c => tint x m (fun d =>
        Wi W (c + d) * (1 - ZF ℓ W x h t d))) := by
      unfold LFk
      rw [mul_div_cancel₀ _ hp.ne', hjm', tint_comm x j m
        (fun c d => Wi W (c + d) * (1 - ZF ℓ W x h t d))]
      refine tint_congr x fun d _ => ?_
      rw [mul_comm, ← tint_mul_left]
      refine tint_congr x fun c _ => ?_
      rw [add_comm, mul_comm]
    have h3 : tint x j (fun c => tint x m (fun d => Fh ℓ W x h c d * (1 - ZF ℓ W x h t d)))
        ≤ tint x j (fun c => tint x m (fun d => Wi W (c + d) * (1 - ZF ℓ W x h t d))) :=
      tint_mono x hx0 fun c _ => tint_mono x hx0 fun d _ =>
        mul_le_mul_of_nonneg_right (Fh_le_Wi c d)
          (by linarith [ZF_le_one hdiag hx hh ht d])
    linarith
  have hLj' := LFk_le hdiag hx hh hhp (show j ≤ ℓ by omega) ht
  have hLm' := LFk_le hdiag hx hh hhp (show m ≤ ℓ by omega) ht
  have h4 : Cst ℓ m j t * (pmass ℓ W x * LFk ℓ W x h j t)
      ≤ Cst ℓ m j t * (pmass ℓ W x * LF ℓ W x h t) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLj' hp.le) hC.le
  have h5 : pmass ℓ W x * LFk ℓ W x h m t ≤ pmass ℓ W x * LF ℓ W x h t :=
    mul_le_mul_of_nonneg_left hLm' hp.le
  nlinarith

end average

/-! ### The pigeonhole step -/

/-- An edge that is not light has a maximal heavy sub-multiset. -/
theorem exists_maxHeavy {e : X → ℕ} (hne : ¬ Light ℓ W x h e) :
    ∃ c, c ≤ e ∧ MaxHeavy ℓ W x h c e := by
  classical
  unfold Light at hne
  push Not at hne
  obtain ⟨c₀, hc₀e, hc₀⟩ := hne
  set Cand := (Fintype.piFinset fun i => Finset.range (e i + 1)).filter
    (fun c => Heavy ℓ W x h c) with hCand
  have hmem : ∀ c, c ∈ Cand ↔ c ≤ e ∧ Heavy ℓ W x h c := by
    intro c
    rw [hCand, Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => (show c i ≤ e i by have h3 : c i < e i + 1 := h1 i; omega), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, h2⟩
      have : c i ≤ e i := h1 i
      omega
  obtain ⟨c, hcC, hmax⟩ := Cand.exists_max_image len ⟨c₀, (hmem c₀).2 ⟨hc₀e, hc₀⟩⟩
  obtain ⟨hce, hcH⟩ := (hmem c).1 hcC
  refine ⟨c, hce, hcH, fun d hd0 hle _ hH => ?_⟩
  have := hmax (c + d) ((hmem _).2 ⟨hle, hH⟩)
  rw [len_add] at this
  have hd : len d ≠ 0 := fun h0 => hd0 ((len_eq_zero_iff d).1 h0)
  omega

open Classical in
/-- Pointwise: a forbidden edge that is not light has a set of positions forming a maximal
heavy subset. -/
theorem nonlight_le_sum (y : Fin (ℓ + 1) → X) :
    (if W (cnt y) ∧ ¬ Light ℓ W x h (cnt y) then (1 : ℝ) else 0)
      ≤ ∑ P ∈ (univ : Finset (Fin (ℓ + 1))).powerset, Fh ℓ W x h (cntS y P) (cntS y Pᶜ) := by
  split_ifs with hW
  · obtain ⟨c, hce, hc⟩ := exists_maxHeavy hW.2
    have hce' : c ≤ cntS y univ := hce
    obtain ⟨P, -, hP⟩ := exists_cntS_eq y univ c hce'
    have hsum : cntS y P + cntS y Pᶜ = cnt y := by rw [cntS_add_compl, cnt_eq_cntI]
    have h1 : Fh ℓ W x h (cntS y P) (cntS y Pᶜ) = 1 := by
      unfold Fh
      rw [hsum, hP]
      simp [hW.1, hc]
    rw [← h1]
    exact Finset.single_le_sum (f := fun P => Fh ℓ W x h (cntS y P) (cntS y Pᶜ))
      (fun P _ => Fh_nonneg _ _) (Finset.mem_powerset.2 (Finset.subset_univ P))
  · exact Finset.sum_nonneg fun P _ => Fh_nonneg _ _

theorem Aj_eq_zero {j : ℕ} (hj : ¬ (2 ≤ j ∧ j ≤ ℓ)) : Aj ℓ W x h j = 0 := by
  unfold Aj
  have : tint x j (fun c => tint x (ℓ + 1 - j) (Fh ℓ W x h c)) = tint x j (fun _ => 0) := by
    refine tint_congr x fun c hc => ?_
    unfold tint
    refine Finset.sum_eq_zero fun d _ => ?_
    have : Fh ℓ W x h c (cnt d) = 0 := by
      by_contra hF
      have hH := (Fh_ne_zero hF).2.1
      exact hj ⟨hc ▸ hH.1, hc ▸ hH.2.1⟩
    rw [this, mul_zero]
  rw [this]
  simp [tint]

theorem Aj_nonneg (hx : ∀ i, 0 ≤ x i) (j : ℕ) : 0 ≤ Aj ℓ W x h j :=
  tint_nonneg x hx fun c _ => tint_nonneg x hx fun d _ => Fh_nonneg c d

open Classical in
/-- `p P*(not light) ≤ ∑_j C(r, j) α_j p`. -/
theorem nonlight_le (hx : ∀ i, 0 ≤ x i) :
    tint x (ℓ + 1) (fun e => if W e ∧ ¬ Light ℓ W x h e then 1 else 0)
      ≤ ∑ i ∈ range (ℓ + 1 + 1), ((ℓ + 1).choose i : ℝ) * Aj ℓ W x h i := by
  calc tint x (ℓ + 1) (fun e => if W e ∧ ¬ Light ℓ W x h e then 1 else 0)
      ≤ ∑ y : Fin (ℓ + 1) → X, (∏ k, x (y k)) *
          ∑ P ∈ (univ : Finset (Fin (ℓ + 1))).powerset, Fh ℓ W x h (cntS y P) (cntS y Pᶜ) := by
        unfold tint
        exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (nonlight_le_sum y)
          (Finset.prod_nonneg fun k _ => hx _)
    _ = ∑ P ∈ (univ : Finset (Fin (ℓ + 1))).powerset, Aj ℓ W x h P.card := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [tint_split x P (fun c d => Fh ℓ W x h c d), Fintype.card_fin]
        rfl
    _ = _ := by
        rw [Finset.sum_powerset_apply_card (fun i => Aj ℓ W x h i), Finset.card_univ,
          Fintype.card_fin]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [nsmul_eq_mul]

/-- **The pigeonhole step**: some `j ∈ [2, ℓ]` has `α_j p ≥ p / (4 r^{j+1})`. -/
theorem exists_alpha (hx : ∀ i, 0 ≤ x i) (hp : 0 < pmass ℓ W x)
    (hP : 1 / 4 ≤ Pnonlight ℓ W x h) :
    ∃ j, 2 ≤ j ∧ j ≤ ℓ ∧ pmass ℓ W x / (4 * ((ℓ : ℝ) + 1) ^ (j + 1)) ≤ Aj ℓ W x h j := by
  classical
  by_contra hcon
  push Not at hcon
  have hr : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have h1 : pmass ℓ W x / 4 ≤ ∑ i ∈ range (ℓ + 1 + 1), ((ℓ + 1).choose i : ℝ) * Aj ℓ W x h i := by
    have := nonlight_le (ℓ := ℓ) (W := W) (h := h) hx
    unfold Pnonlight at hP
    rw [le_div_iff₀ hp] at hP
    linarith
  have hterm : ∀ i ∈ range (ℓ + 1 + 1), ((ℓ + 1).choose i : ℝ) * Aj ℓ W x h i
      ≤ if 2 ≤ i ∧ i ≤ ℓ then pmass ℓ W x / (4 * ((ℓ : ℝ) + 1)) else 0 := by
    intro i _
    split_ifs with hi
    · have hA := (hcon i hi.1 hi.2).le
      have hc : ((ℓ + 1).choose i : ℝ) ≤ ((ℓ : ℝ) + 1) ^ i := by
        exact_mod_cast Nat.choose_le_pow (ℓ + 1) i
      calc ((ℓ + 1).choose i : ℝ) * Aj ℓ W x h i
          ≤ ((ℓ : ℝ) + 1) ^ i * (pmass ℓ W x / (4 * ((ℓ : ℝ) + 1) ^ (i + 1))) :=
            mul_le_mul hc hA (Aj_nonneg hx i) (by positivity)
        _ = pmass ℓ W x / (4 * ((ℓ : ℝ) + 1)) := by
            rw [pow_succ]
            field_simp
    · rw [Aj_eq_zero hi, mul_zero]
  have h2 := Finset.sum_le_sum hterm
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h2
  have hcard : ((range (ℓ + 1 + 1)).filter (fun i => 2 ≤ i ∧ i ≤ ℓ)).card ≤ ℓ := by
    calc ((range (ℓ + 1 + 1)).filter (fun i => 2 ≤ i ∧ i ≤ ℓ)).card
        ≤ (Finset.Icc 2 ℓ).card := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter] at hi
          exact Finset.mem_Icc.2 hi.2
      _ ≤ ℓ := by rw [Nat.card_Icc]; omega
  have hcard' : (((range (ℓ + 1 + 1)).filter (fun i => 2 ≤ i ∧ i ≤ ℓ)).card : ℝ) ≤ ℓ := by
    exact_mod_cast hcard
  have h3 : (((range (ℓ + 1 + 1)).filter (fun i => 2 ≤ i ∧ i ≤ ℓ)).card : ℝ) *
      (pmass ℓ W x / (4 * ((ℓ : ℝ) + 1))) ≤ ℓ * (pmass ℓ W x / (4 * ((ℓ : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_right hcard' (by positivity)
  have h4 : (ℓ : ℝ) * (pmass ℓ W x / (4 * ((ℓ : ℝ) + 1))) < pmass ℓ W x / 4 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-! ### Lemma 4.1 -/

/-- The final comparison: `L ≥ 3 / (16 r^{j+1} (C + 1))` implies `L ≥ 2ℓ t^ℓ / ℓ!`. -/
theorem final_num {m j : ℕ} (hj2 : 2 ≤ j) (hjm : j + m = ℓ + 1) {t L : ℝ} (ht : 0 < t)
    (hts : t ≤ sr ℓ) (hL : 3 / (16 * ((ℓ : ℝ) + 1) ^ (j + 1)) ≤ (Cst ℓ m j t + 1) * L) :
    2 * ℓ * t ^ ℓ / ℓ.factorial ≤ L := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hq := qr_pos (ℓ := ℓ)
  have hq1 : qr ℓ ≤ 1 := qr_le.trans (by norm_num)
  have ht1 : t ≤ 1 := hts.trans sr_le_one
  set q := qr ℓ with hqdef
  set r : ℝ := (ℓ : ℝ) + 1 with hrdef
  have hr : 0 < r := by positivity
  have hrq : r * q = 1 / 4 := by
    rw [hqdef, hrdef]; unfold qr; field_simp
  have hℓr : (ℓ : ℝ) ≤ r := by rw [hrdef]; linarith
  have hfac : (1 : ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hfacℓ : (m.factorial : ℝ) ≤ ℓ.factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  set Q := q ^ (k + 2) * t ^ m with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ1 : Q ≤ 1 := by
    rw [hQ]
    calc q ^ (k + 2) * t ^ m ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hq.le hq1) (pow_le_one₀ ht.le ht1) (by positivity)
            (by norm_num)
      _ = 1 := by norm_num
  -- `C + 1 ≤ 5 m! / Q`.
  have hC1 : Cst ℓ m (k + 2) t + 1 ≤ 5 * m.factorial / Q := by
    unfold Cst
    rw [← hqdef, ← hQ]
    have : 2 ≤ 2 * (m.factorial : ℝ) / Q := by
      rw [le_div_iff₀ hQ0]; nlinarith
    have e : 5 * (m.factorial : ℝ) / Q = 2 * m.factorial / Q + 3 * m.factorial / Q := by ring
    linarith
  have hlhs : 0 < 3 / (16 * r ^ (k + 2 + 1)) := by positivity
  have hC0 : 0 < Cst ℓ m (k + 2) t + 1 := by linarith [Cst_pos (ℓ := ℓ) m (k + 2) ht]
  have hL0 : 0 < L := by
    by_contra hneg
    push Not at hneg
    have : (Cst ℓ m (k + 2) t + 1) * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0.le hneg
    linarith
  have hL' : 3 / (16 * r ^ (k + 2 + 1)) ≤ 5 * m.factorial / Q * L :=
    hL.trans (mul_le_mul_of_nonneg_right hC1 hL0.le)
  -- `160 ℓ r^{k+3} t^{k+1} ≤ 3 q^{k+2}`.
  have hA : 160 * ℓ * r ^ (k + 3) * t ^ (k + 1) ≤ 3 * q ^ (k + 2) := by
    have h1 : t ^ (k + 1) ≤ q ^ (k + 2) * q ^ (k + 4) := by
      calc t ^ (k + 1) ≤ (q ^ 6) ^ (k + 1) := pow_le_pow_left₀ ht.le hts (k + 1)
        _ = q ^ (k + 2) * q ^ (k + 4) * q ^ (4 * k) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ q ^ (k + 2) * q ^ (k + 4) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1) (by positivity)
        _ = _ := mul_one _
    have h2 : (ℓ : ℝ) * r ^ (k + 3) ≤ r ^ (k + 4) := by
      have e4 : r ^ (k + 4) = r * r ^ (k + 3) := by ring
      rw [e4]
      exact mul_le_mul_of_nonneg_right hℓr (by positivity)
    have h3 : r ^ (k + 4) * q ^ (k + 4) ≤ 1 / 256 := by
      rw [← mul_pow, hrq]
      calc (1 / 4 : ℝ) ^ (k + 4) ≤ (1 / 4) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 256 := by norm_num
    have hqk : 0 ≤ q ^ (k + 2) := by positivity
    calc 160 * ℓ * r ^ (k + 3) * t ^ (k + 1) = 160 * ((ℓ : ℝ) * r ^ (k + 3)) * t ^ (k + 1) := by
          ring
      _ ≤ 160 * r ^ (k + 4) * (q ^ (k + 2) * q ^ (k + 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 (by positivity)
            (by positivity)
      _ = 160 * (r ^ (k + 4) * q ^ (k + 4)) * q ^ (k + 2) := by ring
      _ ≤ 160 * (1 / 256) * q ^ (k + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hqk
      _ ≤ 3 * q ^ (k + 2) := by nlinarith
  have hℓeq : ℓ = m + (k + 1) := by omega
  have htℓ : t ^ ℓ = t ^ m * t ^ (k + 1) := by rw [hℓeq, pow_add]
  -- Conclude.
  have hgoal : 2 * ℓ * t ^ ℓ / ℓ.factorial * (5 * m.factorial / Q)
      ≤ 3 / (16 * r ^ (k + 2 + 1)) := by
    rw [hQ, htℓ]
    have hfpos : (0 : ℝ) < ℓ.factorial := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have htm : 0 < t ^ m := by positivity
    have hk3 : r ^ (k + 2 + 1) = r ^ (k + 3) := by ring_nf
    rw [hk3]
    have e : 2 * ↑ℓ * (t ^ m * t ^ (k + 1)) * (5 * ↑m.factorial) * (16 * r ^ (k + 3))
        = (160 * ℓ * r ^ (k + 3) * t ^ (k + 1)) * (m.factorial * t ^ m) := by ring
    rw [e]
    calc (160 * ℓ * r ^ (k + 3) * t ^ (k + 1)) * (m.factorial * t ^ m)
        ≤ (3 * q ^ (k + 2)) * (ℓ.factorial * t ^ m) :=
          mul_le_mul hA (mul_le_mul_of_nonneg_right hfacℓ htm.le) (by positivity)
            (by positivity)
      _ = 3 * (↑ℓ.factorial * (q ^ (k + 2) * t ^ m)) := by ring
  have h5 : 0 < 5 * (m.factorial : ℝ) / Q := by positivity
  have h6 : 2 * ℓ * t ^ ℓ / ℓ.factorial * (5 * m.factorial / Q) ≤ 5 * m.factorial / Q * L :=
    hgoal.trans hL'
  rw [mul_comm (5 * (m.factorial : ℝ) / Q) L] at h6
  exact le_of_mul_le_mul_right h6 h5

/-- **Lemma 4.1.** If edges that are not light have Palm probability at least `1/4`, then
`L(t) ≥ 2ℓ t^ℓ / ℓ!` for `0 < t ≤ s_r`. -/
theorem lemma_4_1 (hdiag : ∀ i, W (Pi.single i (ℓ + 1))) (hx : ∀ i, 0 < x i) (hh : 0 < h)
    (hhp : h ^ ℓ = pmass ℓ W x) (hP : 1 / 4 ≤ Pnonlight ℓ W x h) :
    ∀ t, 0 < t → t ≤ sr ℓ → 2 * ℓ * t ^ ℓ / ℓ.factorial ≤ LF ℓ W x h t := by
  intro t ht hts
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hp : 0 < pmass ℓ W x := hhp ▸ pow_pos hh ℓ
  obtain ⟨j, hj2, hjl, hA⟩ := exists_alpha hx0 hp hP
  have hjm : j + (ℓ + 1 - j) = ℓ + 1 := by omega
  have hineq := alpha_ineq hdiag hx hh hhp ht hts hjm hj2 (by omega)
  refine final_num hj2 hjm ht hts ?_
  have h1 : 3 / 4 * (pmass ℓ W x / (4 * ((ℓ : ℝ) + 1) ^ (j + 1)))
      ≤ (Cst ℓ (ℓ + 1 - j) j t + 1) * pmass ℓ W x * LF ℓ W x h t := by linarith
  have e : 3 / 4 * (pmass ℓ W x / (4 * ((ℓ : ℝ) + 1) ^ (j + 1)))
      = pmass ℓ W x * (3 / (16 * ((ℓ : ℝ) + 1) ^ (j + 1))) := by field_simp; ring
  rw [e, mul_comm (Cst ℓ (ℓ + 1 - j) j t + 1), mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 hp

end

end Papers.turan_poisson_insertion
