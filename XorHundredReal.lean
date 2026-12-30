import SigmoidXorTrajectory

namespace GeneralizedIntervalArithmetic.XorHundredReal
open SigmoidIteration SigmoidXorBatch SigmoidXorStep

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def data : SigmoidXorTrajectory.Data := eval% (SigmoidXorTrajectory.generate 19 88 100)

def certificates := data.2
def row := SigmoidXorTrajectory.row data

private def link := SigmoidXorTrajectory.link 19 88 data

private def block (m : ℕ) := (List.range 10).all (fun j => link (m+j))

section
-- Bound peak memory by resetting the kernel reduction cache every ten steps.
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem b0 : block 0 = true := by decide +kernel
private theorem b10 : block 10 = true := by decide +kernel
private theorem b20 : block 20 = true := by decide +kernel
private theorem b30 : block 30 = true := by decide +kernel
private theorem b40 : block 40 = true := by decide +kernel
private theorem b50 : block 50 = true := by decide +kernel
private theorem b60 : block 60 = true := by decide +kernel
private theorem b70 : block 70 = true := by decide +kernel
private theorem b80 : block 80 = true := by decide +kernel
private theorem b90 : block 90 = true := by decide +kernel

private theorem total : SigmoidXorTrajectory.test 19 88 data 0 100 100 = true := by decide +kernel

end

private theorem checked (i : ℕ) (hi : i < 100) :
    link i = true := by
  have hb (j : Fin 10) : block (10*j.val) = true := by
    fin_cases j
    · exact b0
    · exact b10
    · exact b20
    · exact b30
    · exact b40
    · exact b50
    · exact b60
    · exact b70
    · exact b80
    · exact b90
  have h := List.all_eq_true.mp (hb ⟨i/10,by omega⟩) (i%10) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using h

theorem certified (i : ℕ) (hi : i < 100) :
    L (model (i+1)) < L (model i) ∧ Tight (row i) (L (model i)) (L (model (i+1))) :=
  SigmoidXorTrajectory.certified checked i hi

theorem cumulative :
    L (model 100) < L (model 0) ∧ Tight (row 100) (L (model 0)) (L (model 100)) :=
  SigmoidXorTrajectory.test_sound checked (i := 0) (j := 100) (index := 100) (by decide) le_rfl total

end GeneralizedIntervalArithmetic.XorHundredReal
