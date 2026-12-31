import XorConvergence
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorConvergenceChecks
open SigmoidIteration (model)
open SigmoidXorStep (L)
open SigmoidXorBatch (X)
open XorConvergence
open Filter Topology

-- Pin the loss, update rule, rate and initialization independently of model and L.
theorem historical : StrictAnti (fun n => SigmoidBatch.objective .sum X SigmoidXorBatch.Y
    (SigmoidIteration.iterate (1/2) .sum X SigmoidXorBatch.Y
      (SigmoidGradient.real SigmoidXor.parameters) n)) :=
  strict

-- Span the last replayed update and the first analytic update.
theorem splice : L (model 100001) + L (model 100000)^3 < L (model 99999) :=
  lt_of_le_of_lt (cubic 100000 le_rfl) (descent 99999)

-- No replay or precision parameter at this horizon.
theorem beyond : L (model (10^12+1)) < L (model (10^12)) := descent _

theorem truth_table :
    ∀ i, Tendsto (fun n => SigmoidBackprop.predict (model n) (X i)) atTop
      (𝓝 (![(0:ℝ),1,1,0] i)) := by
  intro i
  have h := prediction i
  fin_cases i <;> norm_num [SigmoidXorBatch.Y,SigmoidXorBatch.targets,
    SigmoidXorBatch.bits,SigmoidXor.target] at h ⊢ <;> exact h

theorem tail (s : ℕ → SigmoidXorTraining.State) (h : ∀ n i, s n i < 2^64) :
    ∃ n ≥ 100000, SigmoidXorTraining.loss (s n) ≤ SigmoidXorTraining.loss (s (n+1)) :=
  stored_limit s h _

end GeneralizedIntervalArithmetic.XorConvergenceChecks

#audit_namespace GeneralizedIntervalArithmetic.XorConvergenceChecks
