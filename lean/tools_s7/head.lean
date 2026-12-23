/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Defs
public import Papers.turan_poisson_insertion.S7Poly

/-!
# The rational certificate of §7.3 and Appendix A.1 (computable part)

This file mirrors `ams/certificates/star_cert.py`. Everything here is computable over `ℚ` and
is evaluated by the kernel (`decide +kernel`) in `S7Kernel*.lean`.

* `IlowComp i`, `JupComp i`: the integrals of `ω E_125(-Υ_i)(t/2)(1 + c_i t)` and
  `ω E_126(-Υ_i)(κ/2)t²` over `[s, t_η] ∪ [t_η, t_max]`, `t_max = 5/2`, computed exactly
  (`integ2`). The flow integral is truncated at `T = t_max` (Lemma 7.1 holds for every finite
  `T ≥ t_η`), so no tail bound is needed.
* `FComp = g · E_17(-3t²/2)` and `csExact j`, the coefficients of the lower bound polynomial
  `u ↦ 4 ∫_s^{t_η} t^j g E_17(-3t²/2) E_55(-tu) dt` for `Γ_j(u)`.
* The literal data `D0L, D1L, DaL, V0L, P0L` (exact values of the polynomial integrals),
  `IloL, JhiL` (rounded bounds for `I_i, J_i`), `FL`, and `csL0, csL1` (coefficients of the
  `Γ` lower bounds rounded down); the kernel checks that they match the computed values.
* The checker `checkAll`: the global sign conditions, the bisection over the twelve intervals
  of the region `m ≤ τ`, the bisection over `[τ, 45]` for `m > τ`, and the region `σ ≥ 45`.
-/

namespace Papers.turan_poisson_insertion.S7

public section

/-- A natural number from little-endian base-`10^30` digits (keeps source lines short). -/
@[expose] def natOf : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 10 ^ 30 * natOf l

/-! ### Polynomials of the certificate -/

/-- `g(t) = c_g (t_η - t)` on `[s, t_η]`. -/
@[expose] def gpQ : List ℚ := [cgQ * tetaQ, -cgQ]

/-- `ω(t) = 1 + w₁ t + w₂ t²` on `[s, t_η]`. -/
@[expose] def w1Q : ℚ := -(8 * tauQ * cgQ * tetaQ)
/-- `ω(t) = 1 + w₁ t + w₂ t²` on `[s, t_η]`. -/
@[expose] def w2Q : ℚ := 8 * tauQ * cgQ

/-- `-Υ_i(t) = -c_i t - 7t²/3`. -/
@[expose] def upsQ (i : ℕ) : List ℚ := [0, -cQ i, -(7 / 3)]

/-- `∫_s^{t_η} t^j ω(t) dt + ∫_{t_η}^{t_max} t^j dt`. -/
@[expose] def momQ (j : ℕ) : ℚ :=
  (tetaQ ^ (j + 1) - sQ ^ (j + 1)) / ((j : ℚ) + 1)
    + w1Q * (tetaQ ^ (j + 2) - sQ ^ (j + 2)) / ((j : ℚ) + 2)
    + w2Q * (tetaQ ^ (j + 3) - sQ ^ (j + 3)) / ((j : ℚ) + 3)
    + (tmaxQ ^ (j + 1) - tetaQ ^ (j + 1)) / ((j : ℚ) + 1)

/-- `∑_j a_j momQ (j₀ + j)`. -/
@[expose] def integ2Aux : ℕ → List ℚ → ℚ
  | _, [] => 0
  | j, a :: p => a * momQ j + integ2Aux (j + 1) p

/-- `∫_s^{t_η} ω A + ∫_{t_η}^{t_max} A`, in one pass over the coefficients of `A`. -/
@[expose] def integ2 (A : List ℚ) : ℚ := integ2Aux 0 A

/-- The certified lower bound for `I_i` (with `T = t_max`). -/
@[expose] def IlowComp (i : ℕ) : ℚ :=
  integ2 (pmul (pexp (upsQ i) 125) [0, 1 / 2, cQ i / 2])

/-- The certified upper bound for `J_i` (with `T = t_max`). -/
@[expose] def JupComp (i : ℕ) : ℚ :=
  integ2 (pmul (pexp (upsQ i) 126) [0, 0, kapQ / 2])

/-- `g(t) E_17(-3t²/2)`. -/
@[expose] def FComp : List ℚ := pmul (pexp [0, 0, -(3 / 2)] 17) gpQ

/-- `[f 0, f 1, …, f (n-1)]`. -/
@[expose] def genL (f : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => f 0 :: genL (fun i => f (i + 1)) n

/-- Elementwise `≤` of two coefficient lists of equal length. -/
@[expose] def leList : List ℚ → List ℚ → Bool
  | [], [] => true
  | a :: p, b :: q => decide (a ≤ b) && leList p q
  | _, _ => false

/-- `E_n(y)` over `ℚ`. -/
@[expose] def etaQ : ℕ → ℚ → ℚ
  | 0, _ => 1
  | n + 1, y => etaQ n y + y ^ (n + 1) / ((n + 1).factorial : ℚ)

/-- `∫_s^{t_η} P` for the polynomials defining `D_0(0), D_1, D_a, V_0, P_0`. -/
@[expose] def ggQ : List ℚ := pmul gpQ gpQ

/-- `u_t = t - t³/2`. -/
@[expose] def utQ : List ℚ := [0, 1, 0, -(1 / 2)]

/-- `p^n`. -/
@[expose] def ppow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => pmul (ppow p n) p

/-- `v_t = ∑_{j<4} (-τ)^j u_t^{j+1}/(j+1)!` as a polynomial. -/
@[expose] def vpQ : List ℚ :=
  padd (padd (padd (psmul 1 (ppow utQ 1)) (psmul (-tauQ / 2) (ppow utQ 2)))
    (psmul (tauQ ^ 2 / 6) (ppow utQ 3))) (psmul (-(tauQ ^ 3) / 24) (ppow utQ 4))

/-- `D_0(0)`. -/
@[expose] def D0Comp : ℚ := integQ (psmul 4 (pmul ggQ [1, 0, 7 / 2])) sQ tetaQ
/-- `D_1`. -/
@[expose] def D1Comp : ℚ := integQ (psmul 4 (pmul ggQ [0, 2 / 3])) sQ tetaQ
/-- `D_a`. -/
@[expose] def DaComp : ℚ := integQ (psmul 4 (pmul ggQ [1, 0, 2])) sQ tetaQ
/-- `V_0`. -/
@[expose] def V0Comp : ℚ := integQ (psmul 4 (pmul ggQ vpQ)) sQ tetaQ
/-- `P_0`. -/
@[expose] def P0Comp : ℚ := integQ (psmul 4 (pmul ggQ [0, 0, 0, 1])) sQ tetaQ

