import XorLongSeeds
import XorLongStep
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorHundredThousandChecks
open XorGrid (checkpoint)
open XorFast

-- The 10,000-step result is inside the second segment. Changing the
-- arithmetic used to enclose the gradients must preserve the words.
#guard
  let s := (List.range 4400).foldl (fun s _ => adv s) seed1
  s.2 == (checkpoint 1000).2 && realReport init s == XorGrid.realReport XorGrid.start (checkpoint 1000)
    && wordReport init s == XorGrid.wordReport XorGrid.start (checkpoint 1000)

-- The link checks the exact box and the words separately. A proposed
-- starting state cannot replace either half of the next checkpoint.
#guard
  let t := adv seed17
  replay seed17 t 1 && !replay seed17 (seed17.1,t.2) 1 && !replay seed17 (t.1,seed17.2) 1

-- At a row boundary the replay must use the following row. Its outer
-- endpoints must be the supplied states even for malformed proposals.
#guard
  let rows := generate seed1 1
  atBlock seed1 seed2 1 rows 1 == advance seed1 10 &&
    atBlock seed1 seed2 1 [] 0 == seed1 && atBlock seed1 seed2 1 [] 8 == seed2

-- Exercise both signs, including the saturation fallback.
#guard ep Q false (-(XorGrid.scale Q:ℤ)*2^33) == 0
#guard ep Q true ((XorGrid.scale Q:ℤ)*2^33) == XorGrid.scale Q
#guard !onGrid Q 1 && !onGrid Q 0x7ff0000000000000

set_option maxRecDepth 64000 in
set_option maxHeartbeats 5000000 in
theorem endpoint_on_grid : fits seed18 = true := by decide +kernel

end GeneralizedIntervalArithmetic.XorHundredThousandChecks

#audit_namespace GeneralizedIntervalArithmetic.XorHundredThousandChecks
