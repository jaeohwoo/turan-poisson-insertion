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

/-- The polynomial `g(t) E_17(-3t²/2)` (checked in the kernel). -/
@[expose] def FL : List ℚ := [
  (2366805701 : ℚ) / 5000000000,
  -((76787 : ℚ) / 100000),
  -((7100417103 : ℚ) / 10000000000),
  (230361 : ℚ) / 200000,
  (21301251309 : ℚ) / 40000000000,
  -((691083 : ℚ) / 800000),
  -((21301251309 : ℚ) / 80000000000),
  (691083 : ℚ) / 1600000,
  (63903753927 : ℚ) / 640000000000,
  -((2073249 : ℚ) / 12800000),
  -((191711261781 : ℚ) / 6400000000000),
  (6219747 : ℚ) / 128000000,
  (191711261781 : ℚ) / 25600000000000,
  -((6219747 : ℚ) / 512000000),
  -((575133785343 : ℚ) / 358400000000000),
  (18659241 : ℚ) / 7168000000,
  (1725401356029 : ℚ) / 5734400000000000,
  -((55977723 : ℚ) / 114688000000),
  -((575133785343 : ℚ) / 11468800000000000),
  (18659241 : ℚ) / 229376000000,
  (1725401356029 : ℚ) / 229376000000000000,
  -((55977723 : ℚ) / 4587520000000),
  -((5176204068087 : ℚ) / 5046272000000000000),
  (167933169 : ℚ) / 100925440000000,
  (5176204068087 : ℚ) / 40370176000000000000,
  -((167933169 : ℚ) / 807403520000000),
  -((1194508631097 : ℚ) / 80740352000000000000),
  (503799507 : ℚ) / 20992491520000000,
  (3583525893291 : ℚ) / 2260729856000000000000,
  -((1511398521 : ℚ) / 587789762560000000),
  -((3583525893291 : ℚ) / 22607298560000000000000),
  (1511398521 : ℚ) / 5877897625600000000,
  (10750577679873 : ℚ) / 723433553920000000000000,
  -((4534195563 : ℚ) / 188092724019200000000),
  -((32251733039619 : ℚ) / 24596740833280000000000000),
  (13602586689 : ℚ) / 6395152616652800000000]

/-- Exact value of the corresponding integral (checked in the kernel). -/
@[expose] def D0L : ℚ :=
  (45066957738221309496026390572257 : ℚ) / 244140625000000000000000000000000

/-- Exact value of the corresponding integral (checked in the kernel). -/
@[expose] def D1L : ℚ :=
  (36525119704045569448788291 : ℚ) / 1953125000000000000000000000

/-- Exact value of the corresponding integral (checked in the kernel). -/
@[expose] def DaL : ℚ :=
  (10626524087758107046508457581751 : ℚ) / 61035156250000000000000000000000

/-- Exact value of the corresponding integral (checked in the kernel). -/
@[expose] def V0L : ℚ :=
  (natOf [120985109673806030011491317053, 262607969839694586175793725780,
    957011119856106738847417180136, 419] : ℚ) /
  (natOf [0, 0,
    70858001708984375000000000000, 16950] : ℚ)

/-- Exact value of the corresponding integral (checked in the kernel). -/
@[expose] def P0L : ℚ :=
  (105331310684295282111659673526523667 : ℚ) / 48828125000000000000000000000000000000

/-- Rational lower bounds for `I_i` (`T = 5/2`). -/
@[expose] def IloL : ℕ → ℚ
  | 0 => (79484218879931 : ℚ) / 1000000000000000
  | 1 => (79000468049 : ℚ) / 1250000000000
  | 2 => (52290260269751 : ℚ) / 1000000000000000
  | _ => (9097721078659 : ℚ) / 200000000000000

/-- Rational upper bounds for `J_i` (`T = 5/2`). -/
@[expose] def JhiL : ℕ → ℚ
  | 0 => (147272649023241 : ℚ) / 500000000000000
  | 1 => (40179878493761 : ℚ) / 250000000000000
  | 2 => (108066823708849 : ℚ) / 1000000000000000
  | _ => (82663027251697 : ℚ) / 1000000000000000

/-- Rounded-down coefficients of the lower bound polynomial for `Γ_0`. -/
@[expose] def csL0 : List ℚ := [
  (4819274140063038 : ℚ) / (10 ^ 16 : ℕ),
  -((101194075177283031 : ℚ) / (10 ^ 18 : ℕ)),
  (1483553090800793969 : ℚ) / (10 ^ 20 : ℕ),
  -((1751358835769388981 : ℚ) / (10 ^ 21 : ℕ)),
  (17382027528217239952 : ℚ) / (10 ^ 23 : ℕ),
  -((148865753239640413736 : ℚ) / (10 ^ 25 : ℕ)),
  (112117853673540039365 : ℚ) / (10 ^ 26 : ℕ),
  -((753455261234961160735 : ℚ) / (10 ^ 28 : ℕ)),
  (4570517305002727212476 : ℚ) / (10 ^ 30 : ℕ),
  -((2526342490222363174864 : ℚ) / (10 ^ 31 : ℕ)),
  (12824520565958273261616 : ℚ) / (10 ^ 33 : ℕ),
  -((60184775701021072355894 : ℚ) / (10 ^ 35 : ℕ)),
  (26259684072264211590838 : ℚ) / (10 ^ 36 : ℕ),
  -((107048399016376207061043 : ℚ) / (10 ^ 38 : ℕ)),
  (409469241532265204231120 : ℚ) / (10 ^ 40 : ℕ),
  -((147521416751642998908708 : ℚ) / (10 ^ 41 : ℕ)),
  (502273604612424830393123 : ℚ) / (10 ^ 43 : ℕ),
  -((1620994606027317405165759 : ℚ) / (10 ^ 45 : ℕ)),
  (497223939777754554405444 : ℚ) / (10 ^ 46 : ℕ),
  -((1453157604409961301961185 : ℚ) / (10 ^ 48 : ℕ)),
  (4055343537047299266865405 : ℚ) / (10 ^ 50 : ℕ),
  -((1082870592998918209476563 : ℚ) / (10 ^ 51 : ℕ)),
  (2771822864266105413170890 : ℚ) / (10 ^ 53 : ℕ),
  -((6812955860414734939569939 : ℚ) / (10 ^ 55 : ℕ)),
  (1610537051615937530373974 : ℚ) / (10 ^ 56 : ℕ),
  -((3666940138812220727080533 : ℚ) / (10 ^ 58 : ℕ)),
  (805234401733762550418442 : ℚ) / (10 ^ 59 : ℕ),
  -((1707548004984652267820415 : ℚ) / (10 ^ 61 : ℕ)),
  (3500786833233399005926891 : ℚ) / (10 ^ 63 : ℕ),
  -((694668332633842754804341 : ℚ) / (10 ^ 64 : ℕ)),
  (1335535353500608124908004 : ℚ) / (10 ^ 66 : ℕ),
  -((2490112943066667681763511 : ℚ) / (10 ^ 68 : ℕ)),
  (450674882935035630495306 : ℚ) / (10 ^ 69 : ℕ),
  -((792429257357706077009037 : ℚ) / (10 ^ 71 : ℕ)),
  (1354758471637718417091197 : ℚ) / (10 ^ 73 : ℕ),
  -((225371896269134417678646 : ℚ) / (10 ^ 74 : ℕ)),
  (365080674923930033008067 : ℚ) / (10 ^ 76 : ℕ),
  -((576272100082054256531781 : ℚ) / (10 ^ 78 : ℕ)),
  (88695065288925618169595 : ℚ) / (10 ^ 79 : ℕ),
  -((133190724302035892240562 : ℚ) / (10 ^ 81 : ℕ)),
  (195257533029862651583481 : ℚ) / (10 ^ 83 : ℕ),
  -((27960539056152414718438 : ℚ) / (10 ^ 84 : ℕ)),
  (39130973670453364236599 : ℚ) / (10 ^ 86 : ℕ),
  -((53549590503988573084408 : ℚ) / (10 ^ 88 : ℕ)),
  (7169110953042779283437 : ℚ) / (10 ^ 89 : ℕ),
  -((9394036298620542042824 : ℚ) / (10 ^ 91 : ℕ)),
  (12053482289137158649621 : ℚ) / (10 ^ 93 : ℕ),
  -((1515073697008505149419 : ℚ) / (10 ^ 94 : ℕ)),
  (1866362157883798744118 : ℚ) / (10 ^ 96 : ℕ),
  -((2254093538299959150089 : ℚ) / (10 ^ 98 : ℕ)),
  (267010308470150504333 : ℚ) / (10 ^ 99 : ℕ),
  -((310330260102731238316 : ℚ) / (10 ^ 101 : ℕ)),
  (35400890927926154904 : ℚ) / (10 ^ 102 : ℕ),
  -((39650308145640495508 : ℚ) / (10 ^ 104 : ℕ)),
  (43617850831888215146 : ℚ) / (10 ^ 106 : ℕ),
  -((4714170100099811267 : ℚ) / (10 ^ 107 : ℕ))]

/-- Rounded-down coefficients of the lower bound polynomial for `Γ_1`. -/
@[expose] def csL1 : List ℚ := [
  (1011940751772830 : ℚ) / (10 ^ 16 : ℕ),
  -((29671061816015880 : ℚ) / (10 ^ 18 : ℕ)),
  (525407650730816694 : ℚ) / (10 ^ 20 : ℕ),
  -((695281101128689599 : ℚ) / (10 ^ 21 : ℕ)),
  (7443287661982020686 : ℚ) / (10 ^ 23 : ℕ),
  -((67270712204124023620 : ℚ) / (10 ^ 25 : ℕ)),
  (52741868286447281251 : ℚ) / (10 ^ 26 : ℕ),
  -((365641384400218176999 : ℚ) / (10 ^ 28 : ℕ)),
  (2273708241200126857376 : ℚ) / (10 ^ 30 : ℕ),
  -((1282452056595827326162 : ℚ) / (10 ^ 31 : ℕ)),
  (6620325327112317959148 : ℚ) / (10 ^ 33 : ℕ),
  -((31511620886717053909006 : ℚ) / (10 ^ 35 : ℕ)),
  (13916291872128906917935 : ℚ) / (10 ^ 36 : ℕ),
  -((57325693814517128592357 : ℚ) / (10 ^ 38 : ℕ)),
  (221282125127464498363061 : ℚ) / (10 ^ 40 : ℕ),
  -((80363776737987972862900 : ℚ) / (10 ^ 41 : ℕ)),
  (275569083024643958878179 : ℚ) / (10 ^ 43 : ℕ),
  -((895003091599958197929800 : ℚ) / (10 ^ 45 : ℕ)),
  (276099944837892647372625 : ℚ) / (10 ^ 46 : ℕ),
  -((811068707409459853373082 : ℚ) / (10 ^ 48 : ℕ)),
  (2274028245297728239900781 : ℚ) / (10 ^ 50 : ℕ),
  -((609801030138543190897596 : ℚ) / (10 ^ 51 : ℕ)),
  (1566979847895389036101085 : ℚ) / (10 ^ 53 : ℕ),
  -((3865288923878250072897539 : ℚ) / (10 ^ 55 : ℕ)),
  (916735034703055181770133 : ℚ) / (10 ^ 56 : ℕ),
  -((2093609444507782631087951 : ℚ) / (10 ^ 58 : ℕ)),
  (461037961345856112311512 : ℚ) / (10 ^ 59 : ℕ),
  -((980220313305351721659530 : ℚ) / (10 ^ 61 : ℕ)),
  (2014538164638143988932586 : ℚ) / (10 ^ 63 : ℕ),
  -((400660606050182437472402 : ℚ) / (10 ^ 64 : ℕ)),
  (771935012350666981346688 : ℚ) / (10 ^ 66 : ℕ),
  -((1442159625392114017584980 : ℚ) / (10 ^ 68 : ℕ)),
  (261501654928043005412982 : ℚ) / (10 ^ 69 : ℕ),
  -((460617880356824261811008 : ℚ) / (10 ^ 71 : ℕ)),
  (788801636941970461875259 : ℚ) / (10 ^ 73 : ℕ),
  -((131429042972614811882905 : ℚ) / (10 ^ 74 : ℕ)),
  (213220677030360074916758 : ℚ) / (10 ^ 76 : ℕ),
  -((337041248097917349044463 : ℚ) / (10 ^ 78 : ℕ)),
  (51944382477793997973818 : ℚ) / (10 ^ 79 : ℕ),
  -((78103013211945060633393 : ℚ) / (10 ^ 81 : ℕ)),
  (114638210130224900345591 : ℚ) / (10 ^ 83 : ℕ),
  -((16435008941590412979372 : ℚ) / (10 ^ 84 : ℕ)),
  (23026323916715086426295 : ℚ) / (10 ^ 86 : ℕ),
  -((31544088193388228847124 : ℚ) / (10 ^ 88 : ℕ)),
  (4227316334379243919270 : ℚ) / (10 ^ 89 : ℕ),
  -((5544601853003092978826 : ℚ) / (10 ^ 91 : ℕ)),
  (7120846375939974202264 : ℚ) / (10 ^ 93 : ℕ),
  -((895853835784223397177 : ℚ) / (10 ^ 94 : ℕ)),
  (1104505833766979983543 : ℚ) / (10 ^ 96 : ℕ),
  -((1335051542350752521666 : ℚ) / (10 ^ 98 : ℕ)),
  (158268432652392931540 : ℚ) / (10 ^ 99 : ℕ),
  -((184084632825216005506 : ℚ) / (10 ^ 101 : ℕ)),
  (21014663317189462618 : ℚ) / (10 ^ 102 : ℕ),
  -((23553639449219636179 : ℚ) / (10 ^ 104 : ℕ)),
  (25927935550548961966 : ℚ) / (10 ^ 106 : ℕ),
  -((2804082187155169784 : ℚ) / (10 ^ 107 : ℕ))]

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
