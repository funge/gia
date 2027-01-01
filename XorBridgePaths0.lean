import XorBridgePath
import XorBridgePart0
import XorBridgePart1
import XorBridgePart2

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem path0 : Path (first Part0.slabs) (finalSlab Part0.slabs) :=
  block Part0.checked (by decide +kernel)

private theorem path1 : Path (first Part1.slabs) (finalSlab Part1.slabs) :=
  block Part1.checked (by decide +kernel)

private theorem path2 : Path (first Part2.slabs) (finalSlab Part2.slabs) :=
  block Part2.checked (by decide +kernel)

theorem group0 : Path (first Part0.slabs) (finalSlab Part2.slabs) :=
  (path0.join path1 (by decide +kernel)).join path2 (by decide +kernel)

end GeneralizedIntervalArithmetic.XorBridge
