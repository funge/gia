import SigmoidXorTraining

namespace GeneralizedIntervalArithmetic.XorThousandBinary
open SigmoidXorTraining SigmoidXorStep

-- Keep proposal generation separate so the kernel replay can be built
-- independently. A failed search cannot pass the length check.
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

def records : List Record := eval% ((train schedule 1000 start).getD [])

theorem count : records.length = 1000 := by decide +kernel

def state (k : ℕ) := finish start (records.take k)

def total : LossWords :=
  eval% (proposals (bounds (19,88) start .objective)
    (bounds (19,88) (finish start records) .objective))

theorem tightest : Tight total (loss start) (loss (finish start records)) :=
  tight (loss_sound (19,88) start) (loss_sound (19,88) (finish start records)) (by decide +kernel)

end GeneralizedIntervalArithmetic.XorThousandBinary
