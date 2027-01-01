import XorStoredPeak
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorStoredPeakChecks
open SigmoidXorBatch (X Y)
open SigmoidXorTraining (State)
open Filter

noncomputable section

-- Evaluate the summed objective at decoded words, with a real step multiplier.
def value (n : ℕ) (s : State) := (n:ℝ) * SigmoidBatch.objective .sum X Y
  (SigmoidGradient.real (SigmoidXorTraining.params s))

def replay (n : ℕ) := value n (XorGrid.words (XorHundredThousand.history n))

theorem peak (n : ℕ) (hn : n ≤ 100000) (ne : n ≠ 19558) :
    replay n + 27/10^11 < replay 19558 :=
  XorStoredPeak.margin n hn ne

theorem next_best (n : ℕ) (hn : n ≤ 100000) (ne : n ≠ 19558) (ns : n ≠ 19559) :
    replay n < replay 19559 := XorStoredPeak.runner_up n hn ne ns

theorem both_neighbors :
    replay 19557 < replay 19559 ∧
    27/10^11 < replay 19558 - replay 19559 ∧ replay 19558 - replay 19559 < 28/10^11 :=
  ⟨next_best _ (by decide) (by decide) (by decide),XorStoredPeak.gap⟩

theorem endpoint : replay 100000 < replay 19558 :=
  XorStoredPeak.unique _ (by decide) (by decide)

theorem later : ∃ N : ℕ, 100000 < N ∧ ∀ n ≥ N, ∀ s : State,
    (∀ i, s i < 2^64) → replay 19558 < value n s :=
  XorStoredPeak.overtaken

theorem any_continuation (s : ℕ → State) (valid : ∀ n i, s n i < 2^64) :
    Tendsto (fun n => value n (s n)) atTop atTop ∧
    ∀ k, ∃ n > k, value k (s k) < value n (s n) :=
  ⟨XorStoredPeak.diverges s valid,XorStoredPeak.no_maximum s valid⟩

end
end GeneralizedIntervalArithmetic.XorStoredPeakChecks

#audit_namespace GeneralizedIntervalArithmetic.XorStoredPeakChecks
