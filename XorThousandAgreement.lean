import XorLossComparison
import XorThousandBoxes
import XorThousandTrace

namespace GeneralizedIntervalArithmetic.XorThousand
open SigmoidXorStep SigmoidXorTraining XorLossComparison

-- Traverse the lists in lockstep. Repeated indexing from the head
-- makes both the work and the kernel reduction cache grow quadratically.
private def aligned (p : LossWords × Record) : Bool :=
  let a := p.1
  let b := p.2.2.2
  close a.1 b.1 && close a.2.1 b.2.1

private def pairs := XorThousandReal.data.2.zip XorThousandBinary.records

set_option maxRecDepth 64000
set_option maxHeartbeats 20000000

private theorem length : pairs.length = 1000 := by decide +kernel

private theorem aligned_all : pairs.all aligned = true := by decide +kernel

theorem agreement (i : ℕ) (hi : i < 1000) :
    let a := XorThousandReal.row i
    let b := (XorThousandBinary.records[i]'(by rwa [XorThousandBinary.count])).2.2
    (close a.1 b.1 && close a.2.1 b.2.1) = true := by
  have hi' : i < pairs.length := by rwa [length]
  have hm := List.getElem_mem hi'
  unfold pairs at hm hi'
  rw [List.getElem_zip] at hm
  have h := List.all_eq_true.mp aligned_all _ hm
  have ha : i < XorThousandReal.data.2.length := by
    rw [List.length_zip,lt_min_iff] at hi'
    exact hi'.1
  simp only [XorThousandReal.row,SigmoidXorTrajectory.row,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ha,Option.getD_some]
  exact h

end GeneralizedIntervalArithmetic.XorThousand
