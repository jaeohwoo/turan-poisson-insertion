/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Cert

/-!
# Kernel evaluation of the certificate: the bounds for `I_i`

Each statement evaluates an exact integral of a polynomial of degree about 250 with rational
coefficients (`decide +kernel`, roughly 25 seconds each).
-/

namespace Papers.turan_poisson_insertion.S7

public section

theorem Ilow_0 : IloL 0 ≤ IlowComp 0 := by decide +kernel

theorem Ilow_1 : IloL 1 ≤ IlowComp 1 := by decide +kernel

theorem Ilow_2 : IloL 2 ≤ IlowComp 2 := by decide +kernel

theorem Ilow_3 : IloL 3 ≤ IlowComp 3 := by decide +kernel

end

end Papers.turan_poisson_insertion.S7
