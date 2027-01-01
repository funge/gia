import XorBridgePath
import XorBridgePart3
import XorBridgePart4
import XorBridgePart5

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem path3 : Path (first Part3.slabs) (finalSlab Part3.slabs) :=
  block Part3.checked (by decide +kernel)

private theorem path4 : Path (first Part4.slabs) (finalSlab Part4.slabs) :=
  block Part4.checked (by decide +kernel)

private theorem path5 : Path (first Part5.slabs) (finalSlab Part5.slabs) :=
  block Part5.checked (by decide +kernel)

theorem group1 : Path (first Part3.slabs) (finalSlab Part5.slabs) :=
  (path3.join path4 (by decide +kernel)).join path5 (by decide +kernel)

end GeneralizedIntervalArithmetic.XorBridge
