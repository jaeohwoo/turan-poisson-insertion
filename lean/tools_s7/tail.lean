
/-! ### The `Γ` lower bounds -/

/-- The exact coefficients `4 (-1)^i / i! ∫_s^{t_η} t^{i+j} F` of the `Γ_j` lower bound. -/
@[expose] def csExact (j : ℕ) : List ℚ :=
  genL (fun i => 4 * integQ (pshift (i + j) FL) sQ tetaQ * (-1) ^ i / (i.factorial : ℚ)) 56

/-- The rounded coefficients used by the checker. -/
@[expose] def csL (j : ℕ) : List ℚ := if j = 0 then csL0 else csL1

/-! ### The checker -/

/-- `R_f = V_0 + (3/2) D_1`. -/
@[expose] def RfL : ℚ := V0L + 3 / 2 * D1L
/-- `C = v^{-2} - 1`. -/
@[expose] def CcQ : ℚ := 1 / vQ ^ 2 - 1
/-- `2 π_i I_i y_i`. -/
@[expose] def rowA (i : ℕ) : ℚ := 2 * piQ i * IloL i * yQ i
/-- `π_i (5 d_i I_i + J_i)`. -/
@[expose] def rowB (i : ℕ) : ℚ := piQ i * (5 * dQ i * IloL i + JhiL i)
/-- `𝒞₀ = -C - P₀ - ∑ π_i I_i y_i²`. -/
@[expose] def baseQ : ℚ :=
  -(CcQ + P0L) - (piQ 0 * IloL 0 * yQ 0 ^ 2 + piQ 1 * IloL 1 * yQ 1 ^ 2
    + piQ 2 * IloL 2 * yQ 2 ^ 2 + piQ 3 * IloL 3 * yQ 3 ^ 2)
/-- One term of the sum in (7.2). -/
@[expose] def rowT (i : ℕ) (z : ℚ) : ℚ := rowA i - rowB i * z / 3
/-- The sum in (7.2) over `i' ≥ i`. -/
@[expose] def tailQ (i : ℕ) (z : ℚ) : ℚ :=
  (if i ≤ 0 then rowT 0 z else 0) + (if i ≤ 1 then rowT 1 z else 0)
    + (if i ≤ 2 then rowT 2 z else 0) + (if i ≤ 3 then rowT 3 z else 0)
/-- Lower bound for `B(z)`: `(1 - E_20(-svz))/v²`. -/
@[expose] def BlowQ (z : ℚ) : ℚ := (1 - etaQ 20 (-(sQ * vQ * z))) / vQ ^ 2
/-- Lower bound for `Γ_j(z)`. -/
@[expose] def GlowQ (j : ℕ) (z : ℚ) : ℚ := max 0 (pevalQ (csL j) z)

/-- The substitute for `∑ k_i²` in the region `m ≤ d`. -/
@[expose] def uQ (n : ℕ) (d g1 z : ℚ) : ℚ :=
  if g1 ≤ RfL then z ^ 2 / 3 else n * d ^ 2 + (z - n * d) ^ 2
/-- The quadratic lower bound in the region `d_{i-1} < m ≤ d_i`. -/
@[expose] def lowPQ (i n : ℕ) (g0 g1 B z : ℚ) : ℚ :=
  baseQ + tailQ i z + (B + z * (g0 - D0L - D1L * z) + g1 * (z ^ 2 - uQ n (dQ i) g1 z)
    + V0L * z ^ 2 / 3 + RfL * (uQ n (dQ i) g1 z - z ^ 2 / 3)) / 3
/-- The smallest Bernstein coefficient of a quadratic with values `a, m, b`. -/
@[expose] def bern3 (a m b : ℚ) : ℚ := min (min a b) (2 * m - (a + b) / 2)
/-- The test on one interval of the region `m ≤ τ`. -/
@[expose] def lowCore (i n : ℕ) (l h g0 g1 B : ℚ) : Bool :=
  decide (0 ≤ l) && decide ((n : ℚ) * dQ i ≤ l) && decide (h ≤ ((n : ℚ) + 1) * dQ i)
    && decide (l ≤ h) && decide (epsQ < bern3 (lowPQ i n g0 g1 B l)
      (lowPQ i n g0 g1 B ((l + h) / 2)) (lowPQ i n g0 g1 B h))
/-- The test on `[l, h]` for row `i` and cell `[n d_i, (n+1) d_i]`. -/
@[expose] def lowOK (i n : ℕ) (l h : ℚ) : Bool :=
  lowCore i n l h (GlowQ 0 h) (GlowQ 1 h) (BlowQ l)

/-- The quadratic part of the bound in the region `m > τ`. -/
@[expose] def highQq (l g0 g1 B Y : ℚ) : ℚ :=
  baseQ + (B + Y * (g0 - D0L - D1L * Y) + g1 * l * (Y - tauQ) + V0L * Y ^ 2 / 3
    + RfL * (3 * tauQ - Y) ^ 2 / 6) / 3
/-- The `δ` part of the bound in the region `m > τ`. -/
@[expose] def highRq (l Y : ℚ) : ℚ := (DaL - tauQ * V0L) * (tauQ * (l - Y) / (tauQ + l - Y)) / 3
/-- The test on one interval of the region `m > τ`. -/
@[expose] def highCore (l h g0 g1 B : ℚ) : Bool :=
  decide (0 ≤ l) && decide (tauQ ≤ h) && decide (min h (3 * tauQ) - l < tauQ)
    && decide (epsQ < min (highQq l g0 g1 B tauQ + highRq l tauQ)
      (highQq l g0 g1 B (min h (3 * tauQ)) + highRq l (min h (3 * tauQ))))
/-- The test on `[l, h]` in the region `m > τ`. -/
@[expose] def highOK (l h : ℚ) : Bool := highCore l h (GlowQ 0 h) (GlowQ 1 h) (BlowQ l)

/-- Bisection: `ok` on `[l, h]`, or recursively on both halves (depth at most `n`). -/
@[expose] def bisect (ok : ℚ → ℚ → Bool) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => ok l h
  | n + 1, l, h => ok l h || (bisect ok n l ((l + h) / 2) && bisect ok n ((l + h) / 2) h)

/-- `d_{i-1}` (and `0` for the first row). -/
@[expose] def loQ (i : ℕ) : ℚ := if i = 0 then 0 else dQ (i - 1)

/-- The three cells `[d_{i-1}, d_i]`, `[d_i, 2d_i]`, `[2d_i, 3d_i]` of row `i`. -/
@[expose] def rowOK (i : ℕ) : Bool :=
  bisect (lowOK i 0) 22 (loQ i) (dQ i) && bisect (lowOK i 1) 22 (dQ i) (2 * dQ i)
    && bisect (lowOK i 2) 22 (2 * dQ i) (3 * dQ i)

/-- The region `σ ≥ 45`. -/
@[expose] def tailOK : Bool :=
  decide (epsQ < baseQ + (BlowQ 45 - 3 * tauQ * (D0L + 3 * tauQ * D1L)) / 3)

/-- The sign conditions of §7.2. -/
@[expose] def globalOK : Bool :=
  decide (0 ≤ V0L) && decide (V0L ≤ 3 / 2 * D1L) && decide (tauQ * V0L ≤ DaL)
    && decide (0 ≤ D0L) && decide (0 ≤ D1L) && decide (0 < IloL 0) && decide (0 < IloL 1)
    && decide (0 < IloL 2) && decide (0 < IloL 3)

/-- The full certificate. -/
@[expose] def checkAll : Bool :=
  globalOK && tailOK && rowOK 0 && rowOK 1 && rowOK 2 && rowOK 3
    && bisect highOK 22 tauQ 45

end

end Papers.turan_poisson_insertion.S7
