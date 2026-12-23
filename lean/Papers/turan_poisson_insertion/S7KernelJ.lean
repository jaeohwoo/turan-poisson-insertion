/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Cert

/-!
# Kernel evaluation of the certificate: the bounds for `J_i`

Each statement evaluates an exact integral of a polynomial of degree about 250 with rational
coefficients (`decide +kernel`, roughly 25 seconds each).
-/

namespace Papers.turan_poisson_insertion.S7

public section

theorem Jup_0 : JupComp 0 ≤ JhiL 0 := by decide +kernel

theorem Jup_1 : JupComp 1 ≤ JhiL 1 := by decide +kernel

theorem Jup_2 : JupComp 2 ≤ JhiL 2 := by decide +kernel

theorem Jup_3 : JupComp 3 ≤ JhiL 3 := by decide +kernel

end

end Papers.turan_poisson_insertion.S7
