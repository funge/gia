import XorBridgePath
import XorBridgePart12
import XorBridgePart13
import XorBridgePart14

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem path12 : Path (first Part12.slabs) (finalSlab Part12.slabs) :=
  block Part12.checked (by decide +kernel)

private theorem path13 : Path (first Part13.slabs) (finalSlab Part13.slabs) :=
  block Part13.checked (by decide +kernel)

private theorem path14 : Path (first Part14.slabs) (finalSlab Part14.slabs) :=
  block Part14.checked (by decide +kernel)

theorem group4 : Path (first Part12.slabs) (finalSlab Part14.slabs) :=
  (path12.join path13 (by decide +kernel)).join path14 (by decide +kernel)

end GeneralizedIntervalArithmetic.XorBridge
