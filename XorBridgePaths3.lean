import XorBridgePath
import XorBridgePart9
import XorBridgePart10
import XorBridgePart11

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem path9 : Path (first Part9.slabs) (finalSlab Part9.slabs) :=
  block Part9.checked (by decide +kernel)

private theorem path10 : Path (first Part10.slabs) (finalSlab Part10.slabs) :=
  block Part10.checked (by decide +kernel)

private theorem path11 : Path (first Part11.slabs) (finalSlab Part11.slabs) :=
  block Part11.checked (by decide +kernel)

theorem group3 : Path (first Part9.slabs) (finalSlab Part11.slabs) :=
  (path9.join path10 (by decide +kernel)).join path11 (by decide +kernel)

end GeneralizedIntervalArithmetic.XorBridge
