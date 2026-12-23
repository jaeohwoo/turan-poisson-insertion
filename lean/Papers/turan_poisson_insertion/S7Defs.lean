/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.Endpoints

/-!
# Section 7: parameters, Palm averages of codegree functions, the integrals of Lemma 7.1

Triples: `ℓ = 2`. A Palm edge is a triple `y : Fin 3 → X` weighted by `x(y₀)x(y₁)x(y₂) W(y)/p`;
`palmE` is the Palm expectation. `K(a,b) = ∫ W(a,b,c) dc` and `k = K/h` is the normalized pair
codegree; `palmK φ` is the Palm expectation of `φ(k₁,k₂,k₃)` with `k₁ = k(y₀,y₁)`,
`k₂ = k(y₀,y₂)`, `k₃ = k(y₁,y₂)`.

The parameters of §5.2 and §7.1 are rational (`sQ`, `tetaQ`, `tauQ`, `cgQ`, `kapQ`, the table
`dQ`, `rhoQ`, `yQ`, `piQ`); real versions are their casts. The integrals `I_i, J_i` are taken over
`[s, T]` for a finite `T ≥ t_η` (see `S7Lemma71.lean`).

The structure `S7Inputs` collects the inputs from Sections 5 and 6 that are used in Section 7,
stated as in the paper: (5.2) `eq:initial`, Lemma 5.3 `lem:M`, (5.5) `eq:matching`
(for every cutoff `0 < d ≤ τ`) and Corollary 6.2 `cor:trade`.
-/

namespace Papers.turan_poisson_insertion.S7

open Finset Papers.turan_poisson_insertion

public section

/-! ### Parameters -/

/-- `s = 0.0281`. -/
@[expose] def sQ : ℚ := 281 / 10000
/-- `t_η = 0.61646`. -/
@[expose] def tetaQ : ℚ := 61646 / 100000
/-- `τ = 0.75104`. -/
@[expose] def tauQ : ℚ := 75104 / 100000
/-- `c_g = 0.76787`. -/
@[expose] def cgQ : ℚ := 76787 / 100000
/-- `κ = 46/5`. -/
@[expose] def kapQ : ℚ := 46 / 5
/-- `v = 1 - s²/2`. -/
@[expose] def vQ : ℚ := 1 - sQ ^ 2 / 2
/-- `t_max = 5/2`. -/
@[expose] def tmaxQ : ℚ := 5 / 2
/-- `ε₃ = 0.04248`. -/
@[expose] def epsQ : ℚ := 4248 / 100000

/-- The cutoffs `d_i` (rows `i = 0, 1, 2, 3` are the paper's rows `1, …, 4`). -/
@[expose] def dQ : ℕ → ℚ
  | 0 => 28346 / 100000
  | 1 => 47499 / 100000
  | 2 => 65957 / 100000
  | _ => 75104 / 100000

/-- The tangent points `ρ_i`. -/
@[expose] def rhoQ : ℕ → ℚ
  | 0 => 7917 / 100000
  | 1 => 17547 / 100000
  | 2 => 24432 / 100000
  | _ => 29380 / 100000

/-- The tangent points `y_i`. -/
@[expose] def yQ : ℕ → ℚ
  | 0 => 35931 / 100000
  | 1 => 51740 / 100000
  | 2 => 66524 / 100000
  | _ => 79277 / 100000

/-- The weights `π_i`. -/
@[expose] def piQ : ℕ → ℚ
  | 0 => 10092 / 100000
  | 1 => 11642 / 100000
  | 2 => 34190 / 100000
  | _ => 44076 / 100000

/-- `c_i = κ ρ_i`. -/
@[expose] def cQ (i : ℕ) : ℚ := kapQ * rhoQ i

/-! ### Real-valued functions of the activity -/

/-- `g(t) = c_g (t_η - t)_+`. -/
@[expose] noncomputable def gR (t : ℝ) : ℝ := (cgQ : ℝ) * max ((tetaQ : ℝ) - t) 0

/-- `ω(t) = 1 - 8 τ η` with `η = t g(t)`. -/
@[expose] noncomputable def omR (t : ℝ) : ℝ := 1 - 8 * (tauQ : ℝ) * (t * gR t)

/-- `Υ_i(t) = 7t²/3 + c_i t`. -/
@[expose] noncomputable def upsR (i : ℕ) (t : ℝ) : ℝ := 7 * t ^ 2 / 3 + (cQ i : ℝ) * t

/-- `u_t = t (1 - t²/2)`. -/
@[expose] noncomputable def utR (t : ℝ) : ℝ := t * (1 - t ^ 2 / 2)

/-- `∑_{j=1}^4 (-τ)^{j-1} u_t^j / j!` (without cutoff). -/
@[expose] noncomputable def vpolyR (t : ℝ) : ℝ :=
  ∑ j ∈ range 4, (-(tauQ : ℝ)) ^ j * utR t ^ (j + 1) / ((j + 1).factorial : ℝ)

/-- The paper's `v_t`: `vpolyR t` for `t ≤ t_η` and `0` for `t > t_η`. -/
@[expose] noncomputable def vtR (t : ℝ) : ℝ := if t ≤ (tetaQ : ℝ) then vpolyR t else 0

/-- `B(u) = (1 - e^{-svu}) / v²`. -/
@[expose] noncomputable def BR (u : ℝ) : ℝ :=
  (1 - Real.exp (-((sQ : ℝ) * (vQ : ℝ) * u))) / (vQ : ℝ) ^ 2

/-- `C = v^{-2} - 1`. -/
@[expose] noncomputable def Cc : ℝ := 1 / (vQ : ℝ) ^ 2 - 1

/-! ### The integrals of Lemma 7.1 -/

/-- Integrand of `I_i`. -/
@[expose] noncomputable def aI (i : ℕ) (t : ℝ) : ℝ :=
  omR t * Real.exp (-upsR i t) * (t / 2 * (1 + (cQ i : ℝ) * t))

/-- Integrand of `J_i`. -/
@[expose] noncomputable def bJ (i : ℕ) (t : ℝ) : ℝ :=
  omR t * Real.exp (-upsR i t) * ((kapQ : ℝ) / 2 * t ^ 2)

/-- `I_i = ∫_s^T ω e^{-Υ_i} (t/2)(1 + c_i t) dt`. -/
@[expose] noncomputable def IR (i : ℕ) (T : ℝ) : ℝ := ∫ t in (sQ : ℝ)..T, aI i t

/-- `J_i = ∫_s^T ω e^{-Υ_i} (κ/2) t² dt`. -/
@[expose] noncomputable def JR (i : ℕ) (T : ℝ) : ℝ := ∫ t in (sQ : ℝ)..T, bJ i t

/-- `Γ_0(u) = 4 ∫_s^{t_η} g e^{-3t²/2 - tu} dt`. -/
@[expose] noncomputable def G0R (u : ℝ) : ℝ :=
  ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * gR t * Real.exp (-(3 * t ^ 2 / 2) - t * u)

/-- `Γ_1(u) = 4 ∫_s^{t_η} t g e^{-3t²/2 - tu} dt`. -/
@[expose] noncomputable def G1R (u : ℝ) : ℝ :=
  ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * t * gR t * Real.exp (-(3 * t ^ 2 / 2) - t * u)

/-- `D_0(u) = 4 ∫_s^{t_η} g² (1 + 2ut/3 + 7t²/2) dt`. -/
@[expose] noncomputable def D0R (u : ℝ) : ℝ :=
  ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * gR t ^ 2 * (1 + 2 * u * t / 3 + 7 * t ^ 2 / 2)

/-- `D_1 = D_0'(u) = 4 ∫_s^{t_η} g² (2t/3) dt`. -/
@[expose] noncomputable def D1R : ℝ :=
  ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * gR t ^ 2 * (2 * t / 3)

/-- `D_a = 4 ∫_s^{t_η} g² (1 + 2t²) dt`. -/
@[expose] noncomputable def DaR : ℝ :=
  ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * gR t ^ 2 * (1 + 2 * t ^ 2)

/-- `V_0 = 4 ∫_s^{t_η} g² v_t dt`. -/
@[expose] noncomputable def V0R : ℝ := ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * gR t ^ 2 * vtR t

/-- `P_0 = 4 ∫_s^{t_η} g² t³ dt`. -/
@[expose] noncomputable def P0R : ℝ := ∫ t in (sQ : ℝ)..(tetaQ : ℝ), 4 * gR t ^ 2 * t ^ 3

/-- `R_f = V_0 + (3/2) D_1`. -/
@[expose] noncomputable def RfR : ℝ := V0R + 3 / 2 * D1R

/-! ### Functions of the three codegrees of a Palm edge -/

/-- `σ = k₁ + k₂ + k₃`. -/
@[expose] def sig3 (k₁ k₂ k₃ : ℝ) : ℝ := k₁ + k₂ + k₃

/-- `m = max_i k_i`. -/
@[expose] noncomputable def mx3 (k₁ k₂ k₃ : ℝ) : ℝ := max k₁ (max k₂ k₃)

/-- The capped codegree `f = min{k, τ}`. -/
@[expose] noncomputable def fcap (k : ℝ) : ℝ := min k (tauQ : ℝ)

/-- `Y = ∑ f_i`. -/
@[expose] noncomputable def Yf (k₁ k₂ k₃ : ℝ) : ℝ := fcap k₁ + fcap k₂ + fcap k₃

/-- `∑ f_i²`. -/
@[expose] noncomputable def Sf2 (k₁ k₂ k₃ : ℝ) : ℝ := fcap k₁ ^ 2 + fcap k₂ ^ 2 + fcap k₃ ^ 2

/-- `V_f = ∑ f_i² - Y²/3`. -/
@[expose] noncomputable def Vf (k₁ k₂ k₃ : ℝ) : ℝ := Sf2 k₁ k₂ k₃ - Yf k₁ k₂ k₃ ^ 2 / 3

/-- `∑_{i<j} f_i f_j`. -/
@[expose] noncomputable def pairf (k₁ k₂ k₃ : ℝ) : ℝ :=
  fcap k₁ * fcap k₂ + fcap k₁ * fcap k₃ + fcap k₂ * fcap k₃

/-- `H = ∑ f_i (σ - k_i)`. -/
@[expose] noncomputable def Hf (k₁ k₂ k₃ : ℝ) : ℝ :=
  fcap k₁ * (sig3 k₁ k₂ k₃ - k₁) + fcap k₂ * (sig3 k₁ k₂ k₃ - k₂)
    + fcap k₃ * (sig3 k₁ k₂ k₃ - k₃)

/-- `δ = ∑ (f_i - f_i²/k_i)` (with `0/0 = 0`). -/
@[expose] noncomputable def delf (k₁ k₂ k₃ : ℝ) : ℝ :=
  (fcap k₁ - fcap k₁ ^ 2 / k₁) + (fcap k₂ - fcap k₂ ^ 2 / k₂) + (fcap k₃ - fcap k₃ ^ 2 / k₃)

/-- `Φ = B(σ) + Y(Γ₀(σ) - D₀(Y)) + Γ₁(σ) H + (D_a - τ V₀) δ + V₀ Y²/3 + R_f V_f`. -/
@[expose] noncomputable def Phi (k₁ k₂ k₃ : ℝ) : ℝ :=
  BR (sig3 k₁ k₂ k₃)
    + Yf k₁ k₂ k₃ * (G0R (sig3 k₁ k₂ k₃) - D0R (Yf k₁ k₂ k₃))
    + G1R (sig3 k₁ k₂ k₃) * Hf k₁ k₂ k₃
    + (DaR - (tauQ : ℝ) * V0R) * delf k₁ k₂ k₃
    + V0R * Yf k₁ k₂ k₃ ^ 2 / 3
    + RfR * Vf k₁ k₂ k₃

/-! ### Palm expectations -/

variable {X : Type*} [Fintype X] [DecidableEq X]

open Classical in
/-- `W(y) ∈ {0, 1}` for a triple of labels. -/
@[expose] noncomputable def Wt (W : (X → ℕ) → Prop) (y : Fin 3 → X) : ℝ :=
  if W (cnt y) then 1 else 0

/-- The Palm expectation `E* F = p⁻¹ ∫ W(y) F(y) dx^{⊗3}(y)`. -/
@[expose] noncomputable def palmE (W : (X → ℕ) → Prop) (x : X → ℝ)
    (F : (Fin 3 → X) → ℝ) : ℝ :=
  (pmass 2 W x)⁻¹ * ∑ y : Fin 3 → X, (∏ j, x (y j)) * Wt W y * F y

/-- `K(a, b) = ∫ W(a, b, c) dc`. -/
@[expose] noncomputable def Kc (W : (X → ℕ) → Prop) (x : X → ℝ) (a b : X) : ℝ :=
  ∑ c, x c * Wt W ![a, b, c]

/-- The normalized pair codegree `k(a, b) = K(a, b) / h`. -/
@[expose] noncomputable def kc (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) (a b : X) : ℝ :=
  Kc W x a b / h

/-- `E* φ(k₁, k₂, k₃)` for the three pair codegrees of a Palm edge. -/
@[expose] noncomputable def palmK (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ)
    (φ : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  palmE W x fun y => φ (kc W x h (y 0) (y 1)) (kc W x h (y 0) (y 2)) (kc W x h (y 1) (y 2))

/-- `β = P*(m > d)`. -/
@[expose] noncomputable def betaD (W : (X → ℕ) → Prop) (x : X → ℝ) (h d : ℝ) : ℝ :=
  palmK W x h fun k₁ k₂ k₃ => if d < mx3 k₁ k₂ k₃ then 1 else 0

/-- `λ_d = (1/3) E*[σ 1{m ≤ d}]`. -/
@[expose] noncomputable def lamD (W : (X → ℕ) → Prop) (x : X → ℝ) (h d : ℝ) : ℝ :=
  1 / 3 * palmK W x h fun k₁ k₂ k₃ => if mx3 k₁ k₂ k₃ ≤ d then sig3 k₁ k₂ k₃ else 0

/-- `λ = E* f(a, b) = E* Y / 3`. -/
@[expose] noncomputable def lamF (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) : ℝ :=
  palmK W x h Yf / 3

/-- `Q₂ = (1/3) E* ∑_{i<j} f_i f_j`. -/
@[expose] noncomputable def Q2F (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) : ℝ :=
  palmK W x h pairf / 3

/-- `Θ_t = (1/3) E*[(1 + 2t²) δ + v_t (∑ f_i² - τ δ)]`. -/
@[expose] noncomputable def ThetaF (W : (X → ℕ) → Prop) (x : X → ℝ) (h t : ℝ) : ℝ :=
  1 / 3 * palmK W x h fun k₁ k₂ k₃ =>
    (1 + 2 * t ^ 2) * delf k₁ k₂ k₃ + vtR t * (Sf2 k₁ k₂ k₃ - (tauQ : ℝ) * delf k₁ k₂ k₃)

/-! ### Inputs from Sections 5 and 6 -/

/-- The estimates of Sections 5 and 6 used in Section 7, for the Gibbs list of `W` at scale `h`
(`h² = p`). `M d` is the mass `M(d)` of §5.3 for a cutoff `0 < d ≤ τ`. -/
structure S7Inputs (W : (X → ℕ) → Prop) (x : X → ℝ) (h : ℝ) (M : ℝ → ℝ) : Prop where
  /-- (5.2) `eq:initial`: `1 - R(s) ≥ (1/3) E* B(σ) - C`. -/
  initial : 1 / 3 * palmK W x h (fun k₁ k₂ k₃ => BR (sig3 k₁ k₂ k₃)) - Cc
    ≤ 1 - RF 2 W x h (sQ : ℝ)
  /-- `M(d) ≥ 0` (it is the mass of a measure). -/
  M_nonneg : ∀ d : ℝ, 0 < d → d ≤ (tauQ : ℝ) → 0 ≤ M d
  /-- Lemma 5.3 `lem:M`: `M ≥ (1 - β)² - 5 d λ_d`. -/
  lem_M : ∀ d : ℝ, 0 < d → d ≤ (tauQ : ℝ) →
    (1 - betaD W x h d) ^ 2 - 5 * d * lamD W x h d ≤ M d
  /-- (5.5) `eq:matching`: `D(t) ≥ (t⁴/8) e^{-7t²/3} M exp(-κ t λ_d / M)` (the right side is `0`
  for `M = 0`, which is automatic in Lean since `0 * _ = 0`). -/
  matching : ∀ d : ℝ, 0 < d → d ≤ (tauQ : ℝ) → ∀ t : ℝ, 0 < t →
    t ^ 4 / 8 * Real.exp (-(7 * t ^ 2 / 3))
        * (M d * Real.exp (-((kapQ : ℝ) * t * lamD W x h d / M d)))
      ≤ DF 2 W x h t
  /-- Corollary 6.2 `cor:trade`, for `0 ≤ 12 τ η ≤ 1`. -/
  trade : ∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 ≤ 12 * (tauQ : ℝ) * η → 12 * (tauQ : ℝ) * η ≤ 1 →
    2 * (1 - 8 * (tauQ : ℝ) * η) * DF 2 W x h t
        + 2 * η * t ^ 2 * Real.exp (-(3 * t ^ 2 / 2))
            * palmK W x h (fun k₁ k₂ k₃ =>
                (Yf k₁ k₂ k₃ + t * Hf k₁ k₂ k₃) * Real.exp (-(t * sig3 k₁ k₂ k₃))) / 3
        - 2 * η ^ 2 * t * ((1 + 7 * t ^ 2 / 2) * lamF W x h + 2 * t * Q2F W x h + t ^ 3
            - ThetaF W x h t)
      ≤ ΔF 2 W x h t + t / h * VresF 2 W x h t

end

end Papers.turan_poisson_insertion.S7
