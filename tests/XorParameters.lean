import XorParameters
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorParametersChecks
open SigmoidXorBatch (X Y)
open XorParameters
open Real (log)
open Filter Topology

-- Project directly from the original seven trainable coordinates.
noncomputable def run (n : ℕ) :=
  SigmoidIteration.iterate (1/2) .sum X Y (SigmoidGradient.real SigmoidXor.parameters) n

theorem direct (i : Fin 2) :
    Tendsto (fun n => (run n).1 i + log n) atTop (𝓝 ((log 9 + log 11)/2)) := by
  conv => arg 1; simp only [← sub_neg_eq_add,← neg_one_mul (log _)]
  fin_cases i
  · exact centered 0
  · exact centered 1

theorem hidden (i : Fin 2) :
    Tendsto (fun n => (run n).2.1 0 i + 4*log (log n)) atTop (𝓝 (log (10/9))) := by
  conv => arg 1; simp only [← sub_neg_eq_add,← neg_mul]
  fin_cases i
  · exact centered 2
  · exact centered 3

theorem hidden_bias :
    Tendsto (fun n => (run n).2.2.1 0 - 2*log (log n)) atTop (𝓝 (log (2/5))) :=
  centered 4

theorem readout :
    Tendsto (fun n => (run n).2.2.2.1 0 + 2*log n) atTop
      (𝓝 (log 4/2 + log 9 + log 11/2)) := by
  conv => arg 1; simp only [← sub_neg_eq_add,← neg_mul]
  exact centered 5

theorem output_bias :
    Tendsto (fun n => (run n).2.2.2.2 - 3/2*log n) atTop (𝓝 (-log 9-log 11/2)) :=
  centered 6

theorem rates (i : Fin 7) :
    Tendsto (fun n => SigmoidXorStep.read (run n) i /
      ![log n,log n,log (log n),log (log n),log (log n),log n,log n] i)
      atTop (𝓝 (![-1,-1,-4,-4,2,-2,(3:ℝ)/2] i)) :=
  rate i

end GeneralizedIntervalArithmetic.XorParametersChecks

#audit_namespace GeneralizedIntervalArithmetic.XorParametersChecks
