/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Papers.turan_poisson_insertion.S7Cert

/-!
# Kernel evaluation of the certificate: the literal data and the checker

All statements are closed Boolean or rational identities, checked by `decide +kernel`.
-/

namespace Papers.turan_poisson_insertion.S7

public section

theorem FComp_eq : FComp = FL := by decide +kernel

theorem D0Comp_eq : D0Comp = D0L := by decide +kernel
theorem D1Comp_eq : D1Comp = D1L := by decide +kernel
theorem DaComp_eq : DaComp = DaL := by decide +kernel
theorem V0Comp_eq : V0Comp = V0L := by decide +kernel
theorem P0Comp_eq : P0Comp = P0L := by decide +kernel

theorem cs0_le : leList csL0 (csExact 0) = true := by decide +kernel
theorem cs1_le : leList csL1 (csExact 1) = true := by decide +kernel

theorem checkAll_true : checkAll = true := by decide +kernel

end

end Papers.turan_poisson_insertion.S7
