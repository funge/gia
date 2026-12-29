import SigmoidBinary64
import SigmoidXor
import AuditPolicy

namespace GeneralizedIntervalArithmetic.SigmoidChecks
open SigmoidBinary64 SigmoidXor

theorem peak : (SigmoidGradient.slopeBounds ⟨0,1,by norm_num⟩).hi = 1/4 := by
  decide +kernel

#guard (SigmoidBounds.bounds 6 32 (.point (-100))).hi < 1/1000000
#guard (SigmoidBounds.bounds 6 32 (.point 100)).lo > 999999/1000000

-- No inputs or hidden units. The output bias derivative at zero is 1/8.
private def empty : SigmoidBackprop.Params ℚ 0 0 :=
  (Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,0)
#guard
  let r := SigmoidGradient.run 4 16 empty Fin.elim0 0
  r.prediction.lo == 1/2 && r.prediction.hi == 1/2 &&
    r.grad.2.2.2.2.lo == 1/8 && r.grad.2.2.2.2.hi == 1/8

-- Two hidden units with opposite readout signs. The direct and hidden
-- paths cancel at the logit, so all three sigmoids are exactly 1/2.
private def mixed : SigmoidBackprop.Params ℚ 2 2 :=
  (![1,2], ![![1,1],![0,1]], ![1,3], ![-2,5], 5/2)

#guard
  let r := SigmoidGradient.run 5 24 mixed ![.point 2,.point (-3)] 2
  let exact := fun (b : QInterval) (x : ℚ) => b.lo == x && b.hi == x
  let g := r.grad
  exact r.prediction (1/2) && exact (g.1 0) (-3/4) && exact (g.1 1) (9/8) &&
    exact (g.2.1 0 0) (3/8) && exact (g.2.1 0 1) (-9/16) &&
    exact (g.2.1 1 0) (-15/16) && exact (g.2.1 1 1) (45/32) &&
    exact (g.2.2.1 0) (3/16) && exact (g.2.2.1 1) (-15/32) &&
    exact (g.2.2.2.1 0) (-3/16) && exact (g.2.2.2.1 1) (-3/16) &&
    exact g.2.2.2.2 (-3/8)

#guard (finish true (.point (1/2))).isSome
#guard (finish true ⟨1/2,1/2+1/2^70,by norm_num⟩).isNone
#guard (finish false ⟨1/2,1/2+1/2^70,by norm_num⟩).isSome
#guard (outward (.point (2^1024))).isNone
#guard
  match finish true (.point (1/2^1075)) with
  | none => false
  | some b => b.lo == 0 && b.hi == 1

-- At all four corners even the strict checker must return every coordinate.
#guard [false,true].all fun u => [false,true].all fun v =>
  let t := table 24 112 parameters (pointInput u v) (target u v) true
  coords.all fun q =>
    let expected := certificate u v q
    match t.get q with
    | none => false
    | some b => b.lo == expected.lo && b.hi == expected.hi

end GeneralizedIntervalArithmetic.SigmoidChecks

#audit_namespace GeneralizedIntervalArithmetic.SigmoidChecks
