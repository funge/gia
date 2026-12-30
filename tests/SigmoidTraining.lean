import SigmoidIteration
import SigmoidXorTraining
import AuditPolicy

namespace GeneralizedIntervalArithmetic.SigmoidTrainingChecks
open SigmoidXorTraining

theorem empty (s : State) : train [] 0 s = some [] ∧ finish s [] = s := ⟨rfl,rfl⟩

theorem exhausted (s : State) : train [] 1 s = none := rfl

-- A coarse enclosure cannot justify the first rounding. A retry must
-- recompute at the same input state and reproduce the one-step result.
#guard (train [(3,10)] 1 start).isNone
#guard
  match train [(3,10),(19,88)] 1 start with
  | some [a] => a.1 == (19,88) && (List.finRange 7).all fun i =>
      coordinate start a i == SigmoidXorStep.trace i
  | _ => false

-- Swapped or omitted updates must not splice together. Changing a word,
-- corrupting the loss certificate or removing a coordinate also fails.
#guard
  match ten with
  | a :: b :: rest =>
    let bad := fun i => if i == (4 : Fin 7) then start i + 1 else start i
    !replay start (b :: a :: rest) && !replay start (a :: rest) &&
      !check bad a && !check start (a.1,a.2.1.tail,a.2.2) &&
      !check start (a.1,a.2.1,b.2.2)
  | _ => false

-- The exact-real run retains the uncertainty of the updated parameters.
-- The first enclosure agrees with the earlier single-step certificate.
#guard SigmoidIteration.words 0 == SigmoidXorStep.exactWords

end GeneralizedIntervalArithmetic.SigmoidTrainingChecks

#audit_namespace GeneralizedIntervalArithmetic.SigmoidTrainingChecks
