module

import ScalarProduction

/-! Use the external scalar types directly. -/

open TensorOS.ScalarCheck

example : OSReconstruction.EToRStatement 3 := scalar_production
example : OSReconstruction.EToROSIIStatement 3 := scalar_production_os_ii
example : OSReconstruction.RToEStatement 3 tensorSchwinger := scalar_production_reverse

example (S : OsterwalderSchraderAxioms 3) :
    integerPackets TensorOS.RealDiagonal.ProbeFamily.standard S.S ↔
      Nonempty (OSReconstruction.OSIIOriginalLinearGrowthCondition 3 S) :=
  scalar_production_integer_iff S _

example (S : OsterwalderSchraderAxioms 3) :
    meshPackets S.S ↔ Nonempty (OSReconstruction.OSIIOriginalLinearGrowthCondition 3 S) :=
  scalar_production_mesh_iff S
