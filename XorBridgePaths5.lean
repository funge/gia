import XorBridgePath
import XorBridgePart15
import XorBridgePart16
import XorBridgePart17

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem path15 : Path (first Part15.slabs) (finalSlab Part15.slabs) :=
  block Part15.checked (by decide +kernel)

private theorem path16 : Path (first Part16.slabs) (finalSlab Part16.slabs) :=
  block Part16.checked (by decide +kernel)

private theorem path17 : Path (first Part17.slabs) (finalSlab Part17.slabs) :=
  block Part17.checked (by decide +kernel)

theorem group5 : Path (first Part15.slabs) (finalSlab Part17.slabs) :=
  (path15.join path16 (by decide +kernel)).join path17 (by decide +kernel)

end GeneralizedIntervalArithmetic.XorBridge
