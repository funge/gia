import SigmoidXorBatch
import AuditPolicy

namespace GeneralizedIntervalArithmetic.SigmoidBatchChecks
open SigmoidBatch SigmoidXorBatch

private def zeroNet : SigmoidBackprop.Params ℚ 0 0 :=
  (Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,0)

-- With no rows the total and the shared gradient are both zero.
theorem empty :
    let b := run 3 8 (.sum : Reduction 0) zeroNet Fin.elim0 Fin.elim0
    (b .objective).lo = 0 ∧ (b .objective).hi = 0 ∧
    (b .offset).lo = 0 ∧ (b .offset).hi = 0 := by
  decide +kernel

-- Identical inputs contribute once per occurrence. The last target
-- reverses the sign of one contribution, but leaves its loss unchanged.
theorem repeated :
    let b := fun r => run 3 8 r zeroNet (fun _ => Fin.elim0) ![0,0,1]
    (b .sum .objective).lo = 3/8 ∧ (b .sum .objective).hi = 3/8 ∧
    (b .sum .offset).lo = 1/8 ∧ (b .sum .offset).hi = 1/8 ∧
    (b .mean .objective).lo = 1/8 ∧ (b .mean .objective).hi = 1/8 ∧
    (b .mean .offset).lo = 1/24 ∧ (b .mean .offset).hi = 1/24 := by
  decide +kernel

-- Opposite contributions overflow binary64 individually. Accumulating
-- first permits an exact zero even when the loss is out of range.
#guard
  let t := table 3 8 .sum zeroNet (fun _ => Fin.elim0)
    ![1/2 + 2^1030,1/2 - 2^1030] true
  (t.get .objective).isNone && (t.get .offset).any fun b => b.lo == 0 && b.hi == 0

#guard (lossBounds ⟨0,1,by norm_num⟩ (1/2)).lo == 0

-- Higher precision reproduces all sixteen kernel-checked word pairs.
#guard ([.sum,.mean] : List (Reduction 4)).all fun r =>
  let t := table 24 112 r SigmoidXor.parameters inputs targets true
  entries.all fun q =>
    let expected := certificate r q
    (t.get q).any fun b => b.lo == expected.lo && b.hi == expected.hi

private def width (B : HardwareAddition.Bounds Binary64.Word) : Option ℚ := do
  let l ← Binary64.decode B.lo
  let u ← Binary64.decode B.hi
  return u - l

-- Compare the widths of the optimal enclosures proved in SigmoidXor.tightest
-- and SigmoidXorBatch.tightest. The separate widths are added exactly.
private def eightfold (q : SigmoidBinary64.Coord 2 1) (b : Entry 2 1) : Bool :=
  let individual := fun u v => width (SigmoidXor.certificate u v q)
  match individual false false, individual false true, individual true false,
      individual true true, width (certificate .sum b) with
  | some w, some x, some y, some z, some t => decide (0 < t ∧ w + x + y + z = 8*t)
  | _,_,_,_,_ => false

theorem cancellation :
    eightfold (.direct 0) (.direct 0) = true ∧
    eightfold (.direct 1) (.direct 1) = true ∧
    eightfold .offset .offset = true := by
  decide +kernel

end GeneralizedIntervalArithmetic.SigmoidBatchChecks

#audit_namespace GeneralizedIntervalArithmetic.SigmoidBatchChecks
