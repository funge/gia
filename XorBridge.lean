import XorBridgeEnd
import XorBridgePaths0
import XorBridgePaths1
import XorBridgePaths2
import XorBridgePaths3
import XorBridgePaths4
import XorBridgePaths5
import XorBridgePaths6

namespace GeneralizedIntervalArithmetic.XorBridge
open XorPeak XorScaledDescent

set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

-- Every crossing is covered, including an overshoot of one update.
theorem bridge : Path (first Part0.slabs) (finalSlab Part20.slabs) := by
  have p0 := group0
  have p1 := p0.join group1 (by decide +kernel)
  have p2 := p1.join group2 (by decide +kernel)
  have p3 := p2.join group3 (by decide +kernel)
  have p4 := p3.join group4 (by decide +kernel)
  have p5 := p4.join group5 (by decide +kernel)
  have p6 := p5.join group6 (by decide +kernel)
  exact p6

theorem after_replay : AfterReplay :=
  bridge.descends (start (by decide +kernel)) (fun _ => finish (by decide +kernel))

theorem global_peak :
    StrictMonoOn scaled (Set.Iic 19558) ∧ StrictAntiOn scaled (Set.Ici 19558) ∧
    ∀ n : ℕ, n ≠ 19558 → scaled n < scaled 19558 :=
  global_of_afterReplay after_replay

end GeneralizedIntervalArithmetic.XorBridge
