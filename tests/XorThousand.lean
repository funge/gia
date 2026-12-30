import XorHundred
import XorThousand
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorThousandChecks
open SigmoidXorTraining Binary64Step

-- Higher real precision gives the same tight words over the common
-- prefix. Binary records include all gradients, updates and precisions.
#guard XorThousandBinary.records.take 100 == XorHundredBinary.records
#guard XorThousandReal.data.2.take 100 == XorHundredReal.certificates.take 100
#guard
  let rows := XorThousandBinary.records
  rows.all (fun a => a.1 == (17,72) || a.1 == (19,88)) &&
    (rows.filter (fun a => a.1 == (19,88))).length == 194

-- Changing the first checkpoint after an independently built hundred
-- must fail even with all the original loss certificates in place.
#guard
  let d := XorThousandReal.data
  let corrupted := (d.1.set 100 (d.1.getD 99 []),d.2)
  let linked := SigmoidXorTrajectory.link XorThousandReal.degree XorThousandReal.bits
  linked d 100 && !linked corrupted 100
#guard
  let s := XorThousandBinary.state 100
  let rows := (XorThousandBinary.records.drop 100).take 5
  replay s rows && !replay start rows

-- Step 380 gives an exact midpoint in the output bias.
def offset380 : Trace :=
  let a := XorThousandBinary.records[379]'(by rw [XorThousandBinary.count]; decide)
  coordinate (XorThousandBinary.state 379) a 6

set_option maxRecDepth 64000 in
set_option maxHeartbeats 2000000 in
theorem midpoint380 :
    let t := offset380
    let x := value t.initial - value t.scaled
    t.updated = 0x401b78e6662bd3be ∧
    2*x = value 0x401b78e6662bd3bd + value t.updated ∧
    Binary64Step.check (.point x) t.updated = false ∧
    checkEven x t.updated = true ∧ checkEven x 0x401b78e6662bd3bd = false := by
  decide +kernel

end GeneralizedIntervalArithmetic.XorThousandChecks

#audit_namespace GeneralizedIntervalArithmetic.XorThousandChecks
