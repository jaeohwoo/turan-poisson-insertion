/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Gibbs

/-!
# Harris's inequality for product laws on count vectors (Lemma 5.1)

Count vectors on a finite index set `I` range over the box `{0, …, B}^I`. A product law on the
box has weight `∏ᵢ ρᵢ(nᵢ)` with `ρᵢ ≥ 0`; the Poisson law with means `u`, truncated to the box,
is the case `ρᵢ(k) = uᵢ^k / k!`, i.e. the weight `wt 1 u`. Every feasible list lies in the box
`{0, 1, 2}^X` (`lists_subset_box`), so the Gibbs list `μ_t` is the truncated Poisson law
conditioned on `G`, exactly as in the paper.

Main results:
* `harris_sum`: Harris's inequality `E[F G] ≥ E F · E G` for functions that are nonincreasing in
  every count, for any product weight (proved from the FKG inequality on the distributive
  lattice `(I → Fin (B+1))ᵒᵈ`);
* `harris`: the same for the truncated Poisson law (`expect (box B) u 1`);
* `harris_prod`: `E ∏ₖ Fₖ ≥ ∏ₖ E Fₖ` for nonnegative decreasing `Fₖ`, in particular
  `Π(A₁ ∩ ⋯ ∩ A_k) ≥ ∏ Π(Aᵢ)` for decreasing events (Lemma 5.1(1));
* `harris_cond`: for a decreasing set `S` of count vectors in the box and decreasing `F`,
  `E[F | S] ≥ E F`, which is Lemma 5.1(2) with `B = S` (`harris_cond_event`).
-/

namespace Papers.turan_poisson_insertion

open Finset

public section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The box `{0, …, B}^I` of count vectors. -/
@[expose] def box (B : ℕ) : Finset (I → ℕ) := Fintype.piFinset fun _ => Finset.range (B + 1)

/-- A product weight `∏ᵢ ρᵢ(nᵢ)`. -/
@[expose] noncomputable def pw (ρ : I → ℕ → ℝ) (n : I → ℕ) : ℝ := ∏ i, ρ i (n i)

/-- `F` is nonincreasing in every count on the finset `s`. -/
@[expose] def Decr (s : Finset (I → ℕ)) (F : (I → ℕ) → ℝ) : Prop :=
  ∀ n ∈ s, ∀ m ∈ s, n ≤ m → F m ≤ F n

theorem mem_box {B : ℕ} {n : I → ℕ} : n ∈ box B ↔ ∀ i, n i ≤ B := by
  simp [box, Fintype.mem_piFinset]

theorem zero_mem_box (B : ℕ) : (0 : I → ℕ) ∈ box B := mem_box.2 fun _ => Nat.zero_le _

theorem box_down {B : ℕ} {n m : I → ℕ} (hm : m ∈ box B) (h : n ≤ m) : n ∈ box B :=
  mem_box.2 fun i => (h i).trans (mem_box.1 hm i)

omit [DecidableEq I] in
/-- The truncated Poisson weight is a product weight. -/
theorem wt_one_eq_pw (u : I → ℝ) (n : I → ℕ) :
    wt 1 u n = pw (fun i k => u i ^ k / (k.factorial : ℝ)) n := by
  simp [wt, pw]

/-! ### Sums over the box as sums over a finite distributive lattice -/

/-- The embedding `(I → Fin (B+1)) → (I → ℕ)`. -/
@[expose] def boxEmb (B : ℕ) : (I → Fin (B + 1)) ↪ (I → ℕ) where
  toFun v i := v i
  inj' _ _ h := funext fun i => Fin.ext (congrFun h i)

theorem box_eq_map (B : ℕ) : box B = (Finset.univ : Finset (I → Fin (B + 1))).map (boxEmb B) := by
  ext n
  simp only [mem_box, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun i => ⟨n i, Nat.lt_succ_of_le (h i)⟩, ?_⟩
    funext i; rfl
  · rintro ⟨v, rfl⟩ i
    exact Nat.le_of_lt_succ (v i).isLt

theorem sum_box (B : ℕ) (f : (I → ℕ) → ℝ) :
    ∑ n ∈ box B, f n = ∑ v : I → Fin (B + 1), f (boxEmb B v) := by
  rw [box_eq_map, Finset.sum_map]

/-- Harris's inequality for nonnegative functions, from the FKG inequality. -/
theorem harris_sum_nonneg (B : ℕ) (ρ : I → ℕ → ℝ) (hρ : ∀ i k, 0 ≤ ρ i k)
    {F G : (I → ℕ) → ℝ} (hF : Decr (box B) F) (hG : Decr (box B) G)
    (hF0 : ∀ n ∈ box B, 0 ≤ F n) (hG0 : ∀ n ∈ box B, 0 ≤ G n) :
    (∑ n ∈ box B, pw ρ n * F n) * (∑ n ∈ box B, pw ρ n * G n)
      ≤ (∑ n ∈ box B, pw ρ n) * ∑ n ∈ box B, pw ρ n * (F n * G n) := by
  classical
  simp only [sum_box]
  set e := boxEmb (I := I) B
  have hmem : ∀ v, e v ∈ box B := fun v => by
    rw [box_eq_map]; exact Finset.mem_map_of_mem _ (Finset.mem_univ v)
  have hle : ∀ v w : I → Fin (B + 1), v ≤ w → e v ≤ e w := fun v w h i => h i
  -- work on the order dual
  let μ : (I → Fin (B + 1))ᵒᵈ → ℝ := fun a => pw ρ (e (OrderDual.ofDual a))
  let f : (I → Fin (B + 1))ᵒᵈ → ℝ := fun a => F (e (OrderDual.ofDual a))
  let g : (I → Fin (B + 1))ᵒᵈ → ℝ := fun a => G (e (OrderDual.ofDual a))
  have hμ0 : 0 ≤ μ := fun a => Finset.prod_nonneg fun i _ => hρ _ _
  have hf0 : 0 ≤ f := fun a => hF0 _ (hmem _)
  have hg0 : 0 ≤ g := fun a => hG0 _ (hmem _)
  have hfm : Monotone f := fun a b hab => hF _ (hmem _) _ (hmem _) (hle _ _ hab)
  have hgm : Monotone g := fun a b hab => hG _ (hmem _) _ (hmem _) (hle _ _ hab)
  have hμ : ∀ a b, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b) := by
    intro a b
    refine le_of_eq ?_
    simp only [μ, pw, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ρ i ((OrderDual.ofDual a i : Fin (B + 1)) : ℕ) * ρ i ((OrderDual.ofDual b i : Fin _) : ℕ)
      = ρ i ((OrderDual.ofDual (a ⊓ b) i : Fin (B + 1)) : ℕ)
        * ρ i ((OrderDual.ofDual (a ⊔ b) i : Fin _) : ℕ)
    have e1 : OrderDual.ofDual (a ⊓ b) = OrderDual.ofDual a ⊔ OrderDual.ofDual b := rfl
    have e2 : OrderDual.ofDual (a ⊔ b) = OrderDual.ofDual a ⊓ OrderDual.ofDual b := rfl
    rw [e1, e2]
    simp only [Pi.sup_apply, Pi.inf_apply]
    rcases le_total (OrderDual.ofDual a i) (OrderDual.ofDual b i) with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h, mul_comm]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  have key := fkg f g μ hμ0 hf0 hg0 hfm hgm hμ
  have tr : ∀ φ : (I → Fin (B + 1)) → ℝ,
      ∑ a : (I → Fin (B + 1))ᵒᵈ, φ (OrderDual.ofDual a) = ∑ v, φ v := fun φ =>
    Fintype.sum_equiv OrderDual.ofDual _ _ fun _ => rfl
  have e1 := tr fun v => pw ρ (e v) * F (e v)
  have e2 := tr fun v => pw ρ (e v) * G (e v)
  have e3 := tr fun v => pw ρ (e v)
  have e4 := tr fun v => pw ρ (e v) * (F (e v) * G (e v))
  simp only [μ, f, g] at key
  rw [e1, e2, e3, e4] at key
  exact key

/-- **Harris's inequality** for an arbitrary product weight on the box. -/
theorem harris_sum (B : ℕ) (ρ : I → ℕ → ℝ) (hρ : ∀ i k, 0 ≤ ρ i k)
    {F G : (I → ℕ) → ℝ} (hF : Decr (box B) F) (hG : Decr (box B) G) :
    (∑ n ∈ box B, pw ρ n * F n) * (∑ n ∈ box B, pw ρ n * G n)
      ≤ (∑ n ∈ box B, pw ρ n) * ∑ n ∈ box B, pw ρ n * (F n * G n) := by
  -- shift both functions to be nonnegative
  set a := ∑ n ∈ box B, |F n|
  set b := ∑ n ∈ box B, |G n|
  have ha : ∀ n ∈ box B, 0 ≤ F n + a := fun n hn => by
    have := Finset.single_le_sum (f := fun n => |F n|) (fun _ _ => abs_nonneg _) hn
    have := neg_abs_le (F n); linarith
  have hb : ∀ n ∈ box B, 0 ≤ G n + b := fun n hn => by
    have := Finset.single_le_sum (f := fun n => |G n|) (fun _ _ => abs_nonneg _) hn
    have := neg_abs_le (G n); linarith
  have h := harris_sum_nonneg B ρ hρ (F := fun n => F n + a) (G := fun n => G n + b)
    (fun n hn m hm hnm => by simp only; linarith [hF n hn m hm hnm])
    (fun n hn m hm hnm => by simp only; linarith [hG n hn m hm hnm]) ha hb
  set P := ∑ n ∈ box B, pw ρ n
  set PF := ∑ n ∈ box B, pw ρ n * F n
  set PG := ∑ n ∈ box B, pw ρ n * G n
  have e1 : ∑ n ∈ box B, pw ρ n * (F n + a) = PF + a * P := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P, PF]; ring
  have e2 : ∑ n ∈ box B, pw ρ n * (G n + b) = PG + b * P := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P, PG]; ring
  have e3 : ∑ n ∈ box B, pw ρ n * ((F n + a) * (G n + b))
      = ∑ n ∈ box B, pw ρ n * (F n * G n) + b * PF + a * PG + a * b * P := by
    have : ∀ n, pw ρ n * ((F n + a) * (G n + b))
        = pw ρ n * (F n * G n) + b * (pw ρ n * F n) + a * (pw ρ n * G n) + a * b * pw ρ n :=
      fun n => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, PF, PG, P]
  rw [e1, e2, e3] at h
  nlinarith [h]

/-! ### The truncated Poisson law -/

theorem partition_box_pos (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 < partition (box B) u 1 :=
  partition_pos _ _ zero_le_one hu (zero_mem_box B)

/-- **Lemma 5.1(1)**, Harris's inequality under the (truncated) product Poisson law. -/
theorem harris (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {F G : (I → ℕ) → ℝ}
    (hF : Decr (box B) F) (hG : Decr (box B) G) :
    expect (box B) u 1 F * expect (box B) u 1 G ≤ expect (box B) u 1 (fun n => F n * G n) := by
  have hρ : ∀ i k, 0 ≤ u i ^ k / (k.factorial : ℝ) := fun i k => by
    have := hu i; positivity
  have h := harris_sum B _ hρ hF hG
  simp only [← wt_one_eq_pw] at h
  have hZ := partition_box_pos B hu
  unfold expect
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  unfold partition at hZ ⊢
  have h2 := mul_le_mul_of_nonneg_right h hZ.le
  beta_reduce
  nlinarith [h2]

theorem decr_prod {κ : Type*} (s : Finset κ) {B : ℕ} (F : κ → (I → ℕ) → ℝ)
    (hF : ∀ k ∈ s, Decr (box B) (F k)) (h0 : ∀ k ∈ s, ∀ n ∈ box B, 0 ≤ F k n) :
    Decr (box B) (fun n => ∏ k ∈ s, F k n) := by
  intro n hn m hm hnm
  exact Finset.prod_le_prod₀ (fun k hk => h0 k hk m hm) (fun k hk => hF k hk n hn m hm hnm)

/-- **Lemma 5.1(1)**, iterated: `E ∏ₖ Fₖ ≥ ∏ₖ E Fₖ` for nonnegative decreasing `Fₖ`. -/
theorem harris_prod {κ : Type*} (s : Finset κ) (B : ℕ) {u : I → ℝ}
    (hu : ∀ i, 0 ≤ u i) (F : κ → (I → ℕ) → ℝ) (hF : ∀ k ∈ s, Decr (box B) (F k))
    (h0 : ∀ k ∈ s, ∀ n ∈ box B, 0 ≤ F k n) :
    ∏ k ∈ s, expect (box B) u 1 (F k) ≤ expect (box B) u 1 (fun n => ∏ k ∈ s, F k n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (expect_const 1 (partition_box_pos B hu).ne').ge
  | @insert a s ha ih =>
    have hF' : ∀ k ∈ s, Decr (box B) (F k) := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have h0' : ∀ k ∈ s, ∀ n ∈ box B, 0 ≤ F k n := fun k hk => h0 k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert ha]
    have hZ := partition_box_pos B hu
    have hEa : 0 ≤ expect (box B) u 1 (F a) :=
      expect_nonneg zero_le_one hu hZ (h0 a (Finset.mem_insert_self a s))
    calc expect (box B) u 1 (F a) * ∏ k ∈ s, expect (box B) u 1 (F k)
        ≤ expect (box B) u 1 (F a) * expect (box B) u 1 (fun n => ∏ k ∈ s, F k n) :=
          mul_le_mul_of_nonneg_left (ih hF' h0') hEa
      _ ≤ expect (box B) u 1 (fun n => F a n * ∏ k ∈ s, F k n) :=
          harris B hu (hF a (Finset.mem_insert_self a s)) (decr_prod s F hF' h0')
      _ = expect (box B) u 1 (fun n => ∏ k ∈ insert a s, F k n) :=
          expect_congr fun n _ => by rw [Finset.prod_insert ha]

/-- **Lemma 5.1(2)**: for a decreasing set `S` inside the box and a decreasing `F`,
`E[F | S] ≥ E F`. -/
theorem harris_cond (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {S : Finset (I → ℕ)}
    (hSB : S ⊆ box B) (hSd : ∀ n m, m ∈ S → n ≤ m → n ∈ S) (h0 : (0 : I → ℕ) ∈ S)
    {F : (I → ℕ) → ℝ} (hF : Decr (box B) F) :
    expect (box B) u 1 F ≤ expect S u 1 F := by
  classical
  set χ : (I → ℕ) → ℝ := fun n => if n ∈ S then 1 else 0
  have hχ : Decr (box B) χ := by
    intro n _ m _ hnm
    by_cases hm : m ∈ S
    · simp [χ, hm, hSd n m hm hnm]
    · simp only [χ, hm, ite_false]; split_ifs <;> norm_num
  have h := harris B hu hF hχ
  have hZ := partition_box_pos B hu
  have hZS : 0 < partition S u 1 := partition_pos _ _ zero_le_one hu h0
  have eS : ∀ f : (I → ℕ) → ℝ, ∑ n ∈ box B, wt 1 u n * (f n * χ n) = ∑ n ∈ S, wt 1 u n * f n := by
    intro f
    rw [← Finset.sum_subset hSB (fun n _ hn => by simp [χ, hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [χ, hn]
  have e1 : expect (box B) u 1 (fun n => F n * χ n)
      = (∑ n ∈ S, wt 1 u n * F n) / partition (box B) u 1 := by
    unfold expect; rw [eS]
  have e2 : expect (box B) u 1 χ = partition S u 1 / partition (box B) u 1 := by
    unfold expect partition
    congr 1
    have := eS (fun _ => 1)
    simp only [one_mul, mul_one] at this
    rw [← this]
  rw [e1, e2] at h
  unfold expect
  rw [le_div_iff₀ hZS]
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hZ] at h
  unfold expect at h
  linarith

/-- Lemma 5.1(2) for events: `Π(A | B) ≥ Π(A)` for decreasing events `A` and `B`. -/
theorem harris_cond_event (B : ℕ) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {S : Finset (I → ℕ)}
    (hSB : S ⊆ box B) (hSd : ∀ n m, m ∈ S → n ≤ m → n ∈ S) (h0 : (0 : I → ℕ) ∈ S)
    (A : (I → ℕ) → Prop) [DecidablePred A] (hA : ∀ n m, A m → n ≤ m → A n) :
    expect (box B) u 1 (fun n => if A n then 1 else 0)
      ≤ expect S u 1 (fun n => if A n then 1 else 0) := by
  refine harris_cond B hu hSB hSd h0 fun n _ m _ hnm => ?_
  by_cases hm : A m
  · simp [hm, hA n m hm hnm]
  · simp only [hm, ite_false]; split_ifs <;> norm_num

end

end Papers.turan_poisson_insertion
