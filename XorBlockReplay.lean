import XorBlocks

namespace GeneralizedIntervalArithmetic.XorBlocks
open XorGrid (seven)
open XorTerminal (run train roundWord)
open SigmoidXorTraining (start State loss)

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

-- Two adjacent steps continue the kernel-verified prefix. Exercise both
-- the single-step transition and the strict translated-cell check.
def first : Point := ⟨13844767620678564174,13844676856068269850,4615432338333081518,
  13849550415588896110,4624051126699833005⟩
def second : Point := ⟨13844767626390803320,13844676858279928852,4615432342827127821,
  13849550421168770738,4624051135244541671⟩
def next : Block := ⟨1,⟨5712239146,2211659002,4494046303,5579874628,8544708666⟩⟩

theorem continued : run start 100002 = seven second :=
  verify_sound (ss:=[.single first,.block next]) (steps:=2) (by decide +kernel) checkpoint

-- Later inputs come from the external replay. Lean checks the entire
-- trajectory from each supplied point. The gaps remain open.
-- At the step from 383,935 the output bias crosses 16.
def lowSide : Point := ⟨13845533278975326378,13844956389201230257,4615999319692034431,
  13850300377402639639,4625196815560930531⟩
def highSide : Point := ⟨13845533280452504938,13844956389710195508,4615999320722642654,
  13850300378853030272,4625196817540715295⟩

theorem crossing : train roundWord (seven lowSide) = seven highSide :=
  verify_sound (initial:=seven lowSide) (n:=0) (ss:=[.single highSide]) (steps:=1)
    (by decide +kernel) rfl

def late : Point := ⟨13851790011659965718,13846996815918661698,4618146354632722715,
  13856389865497664240,4630999673008145002⟩
def billion : Block := ⟨1000000000,⟨35,10,10,35,26⟩⟩
def eightTrillion : Point := ⟨13851790046659965718,13846996825918661698,4618146364632722715,
  13856389900497664240,4630999699008145002⟩

theorem late_checked : billion.check late = true := by decide +kernel

theorem billion_steps (j : ℕ) (hj : j ≤ 1000000000) :
    run (seven late) j = seven (billion.path late j) := by
  simpa using Block.replay late_checked (n:=0) (initial:=seven late) rfl (j:=j) hj

theorem late_endpoint (entry : run start 7999000000000 = seven late) :
    run start 8000000000000 = seven eightTrillion :=
  (Block.replay late_checked entry le_rfl).trans (by decide +kernel)

def early : Point := ⟨13850243920557462133,13846506721476366980,4617655199917818316,
  13854849652251208978,4629840628976394721⟩
def before : Block := ⟨10000,⟨8606,3042,3052,8564,6450⟩⟩
def after : Block := ⟨10000,⟨8605,3042,3052,8564,6450⟩⟩
def later : Point := ⟨13850243920729572133,13846506721537206980,4617655199978858316,
  13854849652422488978,4629840629105394721⟩

theorem before_checked : before.check early = true := by decide +kernel
theorem after_checked : after.check XorRounding.turn.2 = true := by decide +kernel

theorem around_turn :
    verify [.block before,.block after] early 20000 later = true := by
  have eq : before.finish early = XorRounding.turn.2 := by decide +kernel
  simp only [verify,Chunk.check,Chunk.finish,before_checked,eq,after_checked]
  decide +kernel

theorem turn_states {s : State} {n : ℕ} (entry : run s n = seven early) :
    run s (n+9999) = XorGrid.words XorRounding.left ∧
    run s (n+10000) = XorGrid.words XorRounding.turn ∧
    run s (n+10001) = XorGrid.words XorRounding.right ∧
    run s (n+20000) = seven later := by
  have mid : run s (n+10000) = seven XorRounding.turn.2 :=
    (Block.replay before_checked entry le_rfl).trans (by decide +kernel)
  exact ⟨(Block.replay before_checked entry (j:=9999) (by decide)).trans (by decide +kernel),
    mid,(Block.replay after_checked mid (j:=1) (by decide)).trans (by decide +kernel),
    verify_sound around_turn entry⟩

theorem reversal (entry : run start 32654624628 = seven early) :
    let f := fun n => loss (run start n)
    32654634628 * f 32654634628 < 32654634627 * f 32654634627 ∧
    32654634628 * f 32654634628 < 32654634629 * f 32654634629 ∧
    f 32654634629 < f 32654634628 ∧ f 32654634628 < f 32654634627 := by
  obtain ⟨l,m,r,_⟩ := turn_states entry
  norm_num only [Nat.reduceAdd] at l m r
  dsimp only
  rw [l,m,r]
  exact XorRounding.reversal

end GeneralizedIntervalArithmetic.XorBlocks
