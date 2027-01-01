import XorBridgePath
import XorBridgePart6
import XorBridgePart7
import XorBridgePart8

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem path6 : Path (first Part6.slabs) (finalSlab Part6.slabs) :=
  block Part6.checked (by decide +kernel)

private theorem path7 : Path (first Part7.slabs) (finalSlab Part7.slabs) :=
  block Part7.checked (by decide +kernel)

private theorem path8 : Path (first Part8.slabs) (finalSlab Part8.slabs) :=
  block Part8.checked (by decide +kernel)

theorem group2 : Path (first Part6.slabs) (finalSlab Part8.slabs) :=
  (path6.join path7 (by decide +kernel)).join path8 (by decide +kernel)

end GeneralizedIntervalArithmetic.XorBridge
