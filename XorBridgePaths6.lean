import XorBridgePath
import XorBridgePart18
import XorBridgePart19
import XorBridgePart20

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem path18 : Path (first Part18.slabs) (finalSlab Part18.slabs) :=
  block Part18.checked (by decide +kernel)

private theorem path19 : Path (first Part19.slabs) (finalSlab Part19.slabs) :=
  block Part19.checked (by decide +kernel)

private theorem path20 : Path (first Part20.slabs) (finalSlab Part20.slabs) :=
  block Part20.checked (by decide +kernel)

theorem group6 : Path (first Part18.slabs) (finalSlab Part20.slabs) :=
  (path18.join path19 (by decide +kernel)).join path20 (by decide +kernel)

end GeneralizedIntervalArithmetic.XorBridge
