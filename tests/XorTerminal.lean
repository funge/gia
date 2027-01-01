import XorTerminal
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorTerminalChecks
open XorTerminal
open XorGrid (Five seven)
open Binary64 (Word)
open SigmoidXorTraining (State)
open XorRounding (state sound)

-- Both endpoints of the fine box. The lower one still moves.
def lo : Five Word := ⟨D.lo,W.lo,B.lo,V.lo,C.lo⟩
def hi : Five Word := ⟨D.hi,W.hi,B.hi,V.hi,C.hi⟩
def nextLo : Five Word := ⟨D.lo+1,W.lo,B.lo,V.lo+1,C.lo+1⟩

theorem corners : InBox (seven lo) ∧ InBox (seven hi) := by
  refine ⟨⟨lo,?_,rfl⟩,⟨hi,?_,rfl⟩⟩ <;> unfold Inside Band.has <;> decide

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

private theorem checked {p q : Five Word} (hp : InBox (seven p))
    (test : XorRounding.check (state p) (state q) = true) :
    train roundWord (seven p) = seven q :=
  (agrees hp (of_trace (XorFast.updates (state p)) (sound test))).symm

theorem moving :
    train roundWord (seven lo) = seven nextLo ∧ seven nextLo ≠ seven lo := by
  refine ⟨checked corners.1 (by decide +kernel),?_⟩
  intro eq
  have : D.lo+1 = D.lo := congrFun eq 0
  exact (by decide : D.lo+1 ≠ D.lo) this

theorem frozen : train roundWord (seven hi) = seven hi :=
  checked corners.2 (by decide +kernel)

-- Exactly half a spacing can either advance or freeze. The lower d
-- endpoint has odd significand and its successor is even.
theorem midpoint :
    roundWord ((Binary64Step.value D.lo - D.unit/2 : ℚ) : ℝ) = D.lo+1 ∧
    roundWord ((Binary64Step.value (D.lo+1) - D.unit/2 : ℚ) : ℝ) = D.lo+1 := by
  have nz : val (D.lo+1) ≠ 0 := by
    have h : Binary64Step.value (D.lo+1) ≠ 0 := by decide +kernel
    unfold val
    exact_mod_cast h
  constructor <;> apply unique_word (roundWord_spec _) _ nz <;>
    apply Binary64Step.checkEven_sound <;> decide +kernel

theorem from_moving_corner :
    ∃ k ≤ 1256948, ∀ j ≥ k, run (seven lo) j = run (seven lo) k :=
  stationary corners.1

theorem deadline (s : ℕ → State) (h : InBox (s 484879742938159))
    (steps : ∀ j ≥ 484879742938159, Rounded (s j) (s (j+1))) :
    ∃ k, 484879742938159 ≤ k ∧ k ≤ 484879744195107 ∧ ∀ j ≥ k, s j = s k :=
  trace_stationary s 484879742938159 h steps

end GeneralizedIntervalArithmetic.XorTerminalChecks

#audit_namespace GeneralizedIntervalArithmetic.XorTerminalChecks
