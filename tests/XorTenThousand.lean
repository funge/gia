import XorGridBlocks
import XorGridStep
import XorThousandTrace
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorTenThousandChecks
open XorGrid

-- The two independently proposed stored trajectories agree at step 1,000.
#guard (List.finRange 7).all fun i => words (checkpoint 100) i == XorThousandBinary.state 1000 i

-- Corrupt each half of a checkpoint separately. An otherwise valid
-- replay must fail if either path restarts at the wrong state.
#guard
  let s := checkpoint 999
  let t := walk s 10
  let u := checkpoint 1000
  decide (t = u) && !decide (t = (s.1,u.2)) && !decide (t = (u.1,s.2))

-- At update 2,836 both direct weights land on a midpoint.
-- The inclusive comparison is allowed only on the even side.
def mid := walk (checkpoint 283) 5

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 64000 in
theorem midpoint2836 :
    let t := updates mid 0
    let x := pt (coord wordBits t.initial - coord wordBits t.scaled)
    t.updated = 0xc016e85e1cd2453a ∧ (updates mid 1).updated = t.updated ∧
    cell wordBits x t.updated false = false ∧ cell wordBits x t.updated true = true ∧
    cell wordBits x (t.updated-1) true = false := by
  decide +kernel

-- A rounded proposal and an exactly representable value must not
-- silently turn a failed check into a strict enclosure.
#guard !onGrid wordBits 1
#guard !tight wordBits (pt (scale wordBits))
#guard !valid wordBits 0x7ff0000000000000 (wordBatch start).2.d

end GeneralizedIntervalArithmetic.XorTenThousandChecks

#audit_namespace GeneralizedIntervalArithmetic.XorTenThousandChecks
