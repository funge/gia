import XorLongBatch
import XorDescentBounds

namespace GeneralizedIntervalArithmetic.XorFormBatch
open XorGrid (Five Enc scale pt)
open XorFast (Q)
open SigmoidBackprop (slope Params gradient predict hidden)
open SigmoidXorBatch (X Y bits targets)
open SigmoidBatch (grad)

-- The four-example gradient computation is independent of the order
-- of the enclosure. Only the arithmetic and activation laws vary.
variable {α : Type} [Add α] [Sub α] [Mul α]
variable (literal : ℤ → α) (activate : α → α) (Holds : α → ℝ → Prop)

def Tracks (a : Five α) (p : Params ℝ 2 1) :=
  (∀ i, Holds a.d (p.1 i)) ∧ (∀ i, Holds a.w (p.2.1 0 i)) ∧
  Holds a.b (p.2.2.1 0) ∧ Holds a.v (p.2.2.2.1 0) ∧ Holds a.c p.2.2.2.2

structure Row (α : Type) where
  delta : α
  hiddenDelta : α
  readout : α

@[nospecialize]
-- Keep the higher-order evaluator shared at compile time. Specializations
-- introduce opaque compiler declarations in the audited namespace.
def factor (y : α) := y * (literal (scale Q) - y)
@[nospecialize]
def row (v h o : α) (t : ℤ) : Row α :=
  let a := activate h
  let y := activate (o + v*a)
  let δ := (y - literal t) * factor literal y
  ⟨δ,δ*v*factor literal a,δ*a⟩

@[nospecialize]
def slopes (m : Five α) : Five α :=
  let r := row literal activate m.v m.b m.c 0
  let s := row literal activate m.v (m.b+m.w) (m.c+m.d) (scale Q)
  let t := row literal activate m.v (m.b+m.w+m.w) (m.c+m.d+m.d) 0
  ⟨s.delta+t.delta,s.hiddenDelta+t.hiddenDelta,
   r.hiddenDelta+s.hiddenDelta+s.hiddenDelta+t.hiddenDelta,
   r.readout+s.readout+s.readout+t.readout,r.delta+s.delta+s.delta+t.delta⟩

private def lin (b w : α) : Fin 4 → α := ![b,b+w,b+w,b+w+w]
private def target : Fin 4 → ℤ := ![0,scale Q,scale Q,0]

variable {p : Params ℝ 2 1} {m : Five α}

structure Laws : Prop where
  constant : ∀ {z x}, Enc Q (pt z) x → Holds (literal z) x
  sum : ∀ {a b x y}, Holds a x → Holds b y → Holds (a+b) (x+y)
  diff : ∀ {a b x y}, Holds a x → Holds b y → Holds (a-b) (x-y)
  prod : ∀ {a b x y}, Holds a x → Holds b y → Holds (a*b) (x*y)
  sig : ∀ {a x}, Holds a x → Holds (activate a) (LogisticModelInference.sigmoid x)

variable (law : Laws literal activate Holds)
include law

private theorem linear {b w : α} {c : ℝ} {v : Fin 2 → ℝ}
    (hb : Holds b c) (hw : ∀ i, Holds w (v i)) (i : Fin 4) :
    Holds (lin b w i) (IntervalDotProduct.dot v (X i) + c) := by
  fin_cases i <;> simp [IntervalDotProduct.dot,Fin.sum_univ_two,lin,X,bits]
  · exact hb
  · exact add_comm c (v 1) ▸ law.sum hb (hw 1)
  · exact add_comm c (v 0) ▸ law.sum hb (hw 0)
  · convert law.sum (law.sum hb (hw 0)) (hw 1) using 1
    ring

private theorem factor_sound {a : α} {x : ℝ} (h : Holds a x) :
    Holds (factor literal a) (slope x) := law.prod h (law.diff (law.constant (XorGrid.one Q)) h)

private theorem sample (h : Tracks Holds m p) (i : Fin 4) :
    let r := row literal activate m.v (lin m.b m.w i) (lin m.c m.d i) (target i)
    let g := gradient p (X i) (Y i)
    Holds r.delta g.2.2.2.2 ∧ Holds r.hiddenDelta (g.2.2.1 0) ∧
    Holds r.readout (g.2.2.2.1 0) := by
  obtain ⟨hd,hw,hb,hv,hc⟩ := h
  have ha : Holds (activate (lin m.b m.w i)) (hidden p (X i) 0) :=
    law.sig (linear literal activate Holds law hb hw i)
  have hy : Holds (activate (lin m.c m.d i + m.v * activate (lin m.b m.w i)))
      (predict p (X i)) := by
    apply law.sig
    convert law.sum (linear literal activate Holds law hc hd i) (law.prod hv ha) using 1
    simp [SigmoidBackprop.logit,IntervalDotProduct.dot,Fin.sum_univ_one]
    ring
  have ht : Enc Q (pt (target i)) (Y i) := by
    fin_cases i <;> norm_num [target,Y,targets,bits,SigmoidXor.target,Enc,pt]
  have δ := law.prod (law.diff hy (law.constant ht)) (factor_sound literal activate Holds law hy)
  exact ⟨δ,law.prod (law.prod δ hv) (factor_sound literal activate Holds law ha),law.prod δ ha⟩

set_option maxHeartbeats 1600000 in
theorem slopes_sound (h : Tracks Holds m p) : Tracks Holds (slopes literal activate m) (grad .sum X Y p) := by
  have a := sample literal activate Holds law h 0
  have b := sample literal activate Holds law h 1
  have c := sample literal activate Holds law h 2
  have d := sample literal activate Holds law h 3
  simp only [grad,SigmoidBatch.factor,Rat.cast_one,one_smul,Fin.sum_univ_four,
    Tracks,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  refine ⟨?_,?_,law.sum (law.sum (law.sum a.2.1 b.2.1) c.2.1) d.2.1,
    law.sum (law.sum (law.sum a.2.2 b.2.2) c.2.2) d.2.2,law.sum (law.sum (law.sum a.1 b.1) c.1) d.1⟩
  · intro i
    fin_cases i <;> simp [gradient,X,bits]
    · exact law.sum c.1 d.1
    · exact law.sum b.1 d.1
  · intro i
    fin_cases i <;> simp [gradient,X,bits]
    · exact law.sum c.2.1 d.2.1
    · exact law.sum b.2.1 d.2.1

end GeneralizedIntervalArithmetic.XorFormBatch
