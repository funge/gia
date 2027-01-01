import XorBlockReplay
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorBlockChecks
open XorBlocks
open XorGrid (seven)
open XorTerminal (run train roundWord Rounded)
open SigmoidXorTraining (start State)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

theorem prefix_link : run start 100002 = seven second := continued

theorem billion_endpoint :
    run (seven late) 1000000000 = seven eightTrillion :=
  (billion_steps _ le_rfl).trans (by decide +kernel)

theorem interior (s : ℕ → State) (h : s 0 = seven late)
    (step : ∀ i < 1000000000, Rounded (s i) (s (i+1))) :
    s 500000000 = seven (billion.path late 500000000) := by
  have st (i) (le : i < billion.count) : Rounded (s (0+i)) (s (0+i+1)) := by
    rw [Nat.zero_add]; exact step i le
  simpa using Block.trace late_checked s 0 h st (j:=500000000) (by decide)

-- Using only the independent interval parts of the same evaluation
-- loses enough precision to reject both otherwise valid blocks.
private def independent (b : Block) (p : Point) : Bool :=
  XorGrid.all (XorGrid.zip (fun a z => a.test b.count z.full)
    (b.lanes p) (slopes (b.forms p)))

theorem shared_index :
    independent before early = false ∧ independent after XorRounding.turn.2 = false ∧
    verify [.block before,.block after] early 20000 later = true :=
  ⟨by decide +kernel,by decide +kernel,around_turn⟩

theorem changed_displacement :
    ({before with count := 10001} : Block).check early = false ∧
    ({billion with ticks := {billion.ticks with c := 25}} : Block).check late = false :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem binade :
    (Block.mk 1 ⟨1477178560,508965251,1030608223,1450390633,1979784764⟩).check lowSide = false ∧
    train roundWord (seven lowSide) = seven highSide :=
  ⟨by decide +kernel,crossing⟩

theorem reject :
    ({before with count := 0} : Block).check early = false ∧
    verify [.block before] early 9999 XorRounding.turn.2 = false ∧
    verify [.block before] early 10000 XorRounding.right.2 = false ∧
    verify [.single highSide] first 1 highSide = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end GeneralizedIntervalArithmetic.XorBlockChecks

#audit_namespace GeneralizedIntervalArithmetic.XorBlockChecks
