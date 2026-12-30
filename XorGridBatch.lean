import XorGridSigmoid
import SigmoidIteration

namespace GeneralizedIntervalArithmetic.XorGrid
open SigmoidBackprop (Params gradient loss hidden predict)
open SigmoidXorBatch (X Y θ bits targets)
open SigmoidBatch (grad)
open SigmoidXorStep (L)

-- A shared interval covers both weights independently. The two inputs
-- need not have identical weights for the enclosure argument to apply.
def Covers (p : ℕ) (m : Five I) (q : Params ℝ 2 1) :=
  (∀ i, Enc p m.d (q.1 i)) ∧ (∀ i, Enc p m.w (q.2.1 0 i)) ∧
  Enc p m.b (q.2.2.1 0) ∧ Enc p m.v (q.2.2.2.1 0) ∧ Enc p m.c q.2.2.2.2

variable {p : ℕ} {m : Five I} {q : Params ℝ 2 1}

private def lin (b w : I) : Fin 4 → I :=
  ![b,add b w,add b w,add (add b w) w]

private theorem linear {b w : I} {c : ℝ} {v : Fin 2 → ℝ}
    (hb : Enc p b c) (hw : ∀ i, Enc p w (v i)) (i : Fin 4) :
    Enc p (lin b w i) (IntervalDotProduct.dot v (X i) + c) := by
  fin_cases i <;> simp [IntervalDotProduct.dot,Fin.sum_univ_two,lin,X,bits]
  · exact hb
  · exact add_comm c (v 1) ▸ plus hb (hw 1)
  · exact add_comm c (v 0) ▸ plus hb (hw 0)
  · convert plus (plus hb (hw 0)) (hw 1) using 1
    ring

private def labels (p : ℕ) : Fin 4 → ℤ := ![0,scale p,scale p,0]

-- Keep the batch argument independent of how sigmoid bounds are computed.
def rowWith (σ : I → I) (p : ℕ) (v h o : I) (t : ℤ) : Row :=
  let a := σ h
  let y := σ (add o (mul p v a))
  let e := sub y (pt t)
  let δ := mul p e (slope p y)
  ⟨half (mul p e e),δ,mul p (mul p δ v) (slope p a),mul p δ a⟩

def batchWith (σ : I → I) (p : ℕ) (m : Five I) : I × Five I :=
  let r := rowWith σ p m.v m.b m.c 0
  let s := rowWith σ p m.v (add m.b m.w) (add m.c m.d) (scale p)
  let t := rowWith σ p m.v (add (add m.b m.w) m.w) (add (add m.c m.d) m.d) 0
  (total r.loss s.loss t.loss,
    ⟨add s.delta t.delta,add s.hidden t.hidden,total r.hidden s.hidden t.hidden,
     total r.readout s.readout t.readout,total r.delta s.delta t.delta⟩)

variable (σ : I → I)
variable (hsig : ∀ {a : I} {x : ℝ}, Enc p a x → Enc p (σ a) (LogisticModelInference.sigmoid x))

def sampleWith (p : ℕ) (m : Five I) (i : Fin 4) :=
  rowWith σ p m.v (lin m.b m.w i) (lin m.c m.d i) (labels p i)

private theorem slope_sound {a : I} {x : ℝ} (ha : Enc p a x) :
    Enc p (slope p a) (SigmoidBackprop.slope x) := times ha (minus (one p) ha)

include hsig in
theorem sample_sound (h : Covers p m q) (i : Fin 4) :
    let r := sampleWith σ p m i
    let g := gradient q (X i) (Y i)
    Enc p r.loss (loss (X i) (Y i) q) ∧ Enc p r.delta g.2.2.2.2 ∧
    Enc p r.hidden (g.2.2.1 0) ∧ Enc p r.readout (g.2.2.2.1 0) := by
  obtain ⟨hd,hw,hb,hv,hc⟩ := h
  have ha : Enc p (σ (lin m.b m.w i)) (hidden q (X i) 0) :=
    hsig (linear hb hw i)
  have hy : Enc p (σ (add (lin m.c m.d i) (mul p m.v (σ (lin m.b m.w i)))))
      (predict q (X i)) := by
    apply hsig
    convert plus (linear hc hd i) (times hv ha) using 1
    simp [SigmoidBackprop.logit,IntervalDotProduct.dot,Fin.sum_univ_one]
    ring
  have ht : Enc p (pt (labels p i)) (Y i) := by
    fin_cases i <;> norm_num [labels,Y,targets,bits,SigmoidXor.target,Enc,pt]
  have he := minus hy ht
  have δ := times he (slope_sound hy)
  refine ⟨?_,δ,times (times δ hv) (slope_sound ha),times δ ha⟩
  rw [loss,pow_two]
  exact halve (times he he)

def exampleLoss (p : ℕ) (m : Five I) (i : Fin 4) := (sampleWith (sig p) p m i).loss

theorem example_sound (h : Covers p m q) (i : Fin 4) :
    Enc p (exampleLoss p m i) (loss (X i) (Y i) q) := (sample_sound (sig p) activate h i).1

private theorem summed {r s t : I} {x y z w : ℝ}
    (hr : Enc p r x) (hs : Enc p s y) (hs' : Enc p s z) (ht : Enc p t w) :
    Enc p (total r s t) (x+y+z+w) := by
  rw [add_assoc (x+y)]
  exact plus (plus hr hs) (plus hs' ht)

set_option maxHeartbeats 1200000 in
include hsig in
theorem batchWith_sound (h : Covers p m q) :
    Enc p (batchWith σ p m).1 (L q) ∧ Covers p (batchWith σ p m).2 (grad .sum X Y q) := by
  have a := sample_sound σ hsig h 0
  have b := sample_sound σ hsig h 1
  have c := sample_sound σ hsig h 2
  have d := sample_sound σ hsig h 3
  simp only [L,SigmoidBatch.objective,grad,SigmoidBatch.factor,Rat.cast_one,one_smul,
    one_mul,Fin.sum_univ_four,Covers,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  refine ⟨summed a.1 b.1 c.1 d.1,?_,?_,summed a.2.2.1 b.2.2.1 c.2.2.1 d.2.2.1,
    summed a.2.2.2 b.2.2.2 c.2.2.2 d.2.2.2,summed a.2.1 b.2.1 c.2.1 d.2.1⟩
  · intro i
    fin_cases i <;> simp [gradient,X,bits]
    · exact plus c.2.1 d.2.1
    · exact plus b.2.1 d.2.1
  · intro i
    fin_cases i <;> simp [gradient,X,bits]
    · exact plus c.2.2.1 d.2.2.1
    · exact plus b.2.2.1 d.2.2.1

theorem batch_sound (h : Covers p m q) :
    Enc p (batch p m).1 (L q) ∧ Covers p (batch p m).2 (grad .sum X Y q) :=
  batchWith_sound (sig p) activate h

theorem advance_sound (h : Covers p m q) :
    Covers p (exactNext m (batch p m).2) (SigmoidStep.step (1/2) .sum X Y q) := by
  obtain ⟨d,w,b,v,c⟩ := (batch_sound h).2
  obtain ⟨hd,hw,hb,hv,hc⟩ := h
  exact ⟨fun i => minus (hd i) (halve (d i)),fun i => minus (hw i) (halve (w i)),
    minus hb (halve b),minus hv (halve v),minus hc (halve c)⟩

theorem initial_sound : Covers realBits (initial realBits) θ := by
  have eq : θ = ((fun _ => ((-42/10:ℚ):ℝ)),(fun _ _ => ((-64/10:ℚ):ℝ)),
      (fun _ => ((22/10:ℚ):ℝ)),(fun _ => ((-94/10:ℚ):ℝ)),((63/10:ℚ):ℝ)) := rfl
  rw [eq]
  norm_num [Covers,initial,realBits,Enc,scale]

end GeneralizedIntervalArithmetic.XorGrid
