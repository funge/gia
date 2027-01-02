import XorShortRound

namespace GeneralizedIntervalArithmetic.XorShort
open XorTerminal (Band val update run train roundWord roundWord_spec model)
open XorBlocks (Form Lane Point Tracks slopes slopes_sound)
open XorGrid (scale I Five all seven pt)
open XorFast (Q)

/-- Positive bounds on the integer word increment of one parameter. -/
structure Strip where
  start : Binary64.Word
  lo : ℕ
  hi : ℕ

namespace Strip
def lane (a : Strip) : Lane := ⟨a.start,1⟩
def band (a : Strip) (n : ℕ) := a.lane.band (n*a.hi)
def input (a : Strip) (n : ℕ) : Form :=
  let b := a.band n
  let u := spacing b
  let l : ℤ := (a.lo*u:ℕ)
  let h : ℤ := (a.hi*u:ℕ)
  ⟨b.box,pt (XorGrid.coord Q a.start),if b.neg then (-h,-l) else (l,h)⟩

-- A single affine lower and upper bound, inflated for gradient rounding.
-- The sign convention makes positive increments increase the magnitude.
def line (a : Strip) (n : ℕ) (z : Form) : Line :=
  let b := a.band n
  let e : ℤ := spacing (gradientBand (z.range (n-1)))
  if b.neg then
    ⟨(z.base.1-e,z.base.2+e),z.rate,spacing b⟩
  else
    ⟨(-z.base.2-e,-z.base.1+e),(-z.rate.2,-z.rate.1),spacing b⟩

def check (a : Strip) (n : ℕ) (z : Form) : Bool :=
  let b := a.band n
  let g := z.range (n-1)
  decide (0 < a.lo ∧ a.lo ≤ a.hi ∧ b.ready ∧ sized b) &&
    covers (gradientBand g) g && (a.line n z).scan a.lo a.hi n

def path (a : Strip) (n : ℕ) (z : Form) (j : ℕ) :=
  a.start + (a.line n z).shift j

variable {a : Strip} {n j : ℕ} {z : Form}

theorem facts (ok : a.check n z = true) :
    (0 < a.lo ∧ a.lo ≤ a.hi ∧ (a.band n).ready ∧ sized (a.band n)) ∧
    covers (gradientBand (z.range (n-1))) (z.range (n-1)) = true ∧
    (a.line n z).scan a.lo a.hi n = true := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok

private theorem inside (ok : a.check n z = true) (hj : j ≤ n) :
    (a.band n).has (a.path n z j) := by
  have bounds := Line.limits (facts ok).2.2 hj
  have le := bounds.2.trans (Nat.mul_le_mul_right a.hi hj)
  simpa [band,lane,Lane.inside,Lane.atStep,path] using (a.lane.inside le)

private theorem position (ok : a.check n z = true) (hj : j ≤ n) :
    (a.band n).orient (val (a.path n z j)) =
    (a.band n).orient (val a.start) + ((a.line n z).shift j:ℝ)*(a.band n).unit :=
  Lane.offset (facts ok).1.2.2.1.1 _ (inside ok hj).2

-- Divide the cumulative displacement by j. The average lies within
-- the proposed rate limits, without assuming a constant increment.
private theorem average {s l h : ℕ} (lo : j*l ≤ s) (hi : s ≤ j*h)
    (le : l ≤ h) : ∃ r : ℝ, l ≤ r ∧ r ≤ h ∧ (s:ℝ) = j*r := by
  by_cases e : j = 0
  · subst j
    simp only [Nat.zero_mul,Nat.le_zero] at hi
    exact ⟨l,le_rfl,by exact_mod_cast le,by simp [hi]⟩
  have p : (0:ℝ) < j := by positivity
  refine ⟨s/(j:ℝ),(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_,
    (mul_div_cancel₀ _ p.ne').symm⟩
  · rw [mul_comm]; exact_mod_cast lo
  · rw [mul_comm]; exact_mod_cast hi

theorem tracks (ok : a.check n z = true) (hj : j ≤ n) :
    Form.Holds j (a.input n) (val (a.path n z j)) := by
  obtain ⟨⟨_,lh,ready,sz⟩,_,scan⟩ := facts ok
  have b := Line.limits scan hj
  obtain ⟨r,l,h,eq⟩ := average b.1 b.2 lh
  have ls := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) (spacing (a.band n)))
  have hs := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (spacing (a.band n)))
  have e := position ok hj
  rw [eq] at e
  refine ⟨Band.contains ready (inside ok hj),val a.start,
    (a.band n).orient (r*(a.band n).unit),Band.contains ready ⟨le_rfl,ready.1.1⟩,
    (XorGrid.grid_sound ready.2.1).2,?_,?_⟩
  · cases hn : (a.band n).neg <;>
      simp only [input,Band.orient,hn,Bool.false_eq_true,↓reduceIte,XorGrid.Enc,
        Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,neg_mul,mul_assoc,size_eq sz,neg_le_neg_iff]
    · exact ⟨ls,hs⟩
    · exact ⟨hs,ls⟩
  · unfold Band.orient at e ⊢
    split_ifs at e ⊢ <;> linarith only [e, mul_assoc (j:ℝ) r ((a.band n).unit:ℝ),
      mul_neg (j:ℝ) (r*((a.band n).unit:ℝ))]

private theorem bound {x : ℝ} {r : Binary64.Word} (ok : a.check n z = true)
    (hj : j < n) (hg : Form.Holds j z x) (hr : Binary64Step.NearestEven x r) :
    let f := a.line n z
    (f.low j:ℝ) ≤ -(a.band n).orient (val r) * scale Q ∧
      -(a.band n).orient (val r) * scale Q ≤ (f.high j:ℝ) := by
  have err := abs_le.mp (error (facts ok).2.1 (hg.enclose (by omega)) hr)
  obtain ⟨_,c,d,_,⟨lc,hc⟩,⟨ld,hd⟩,eq⟩ := hg
  have l := mul_le_mul_of_nonneg_left ld (Nat.cast_nonneg (α:=ℝ) j)
  have h := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) j)
  rw [eq,add_mul,mul_assoc] at err
  cases hn : (a.band n).neg <;>
    simp only [Line.low,Line.high,line,Band.orient,hn,Bool.false_eq_true,↓reduceIte,
      Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,neg_neg,
      mul_neg,neg_mul] <;> constructor <;> linarith only [lc,hc,l,h,err.1,err.2]

theorem step {R : ℝ → Binary64.Word} (rn : ∀ x, Binary64Step.NearestEven x (R x))
    (ok : a.check n z = true) (hj : j < n) {x : ℝ} (hg : Form.Holds j z x) :
    update R (a.path n z j) x = a.path n z (j+1) := by
  obtain ⟨⟨pos,_,ready,sz⟩,_,scan⟩ := facts ok
  obtain ⟨lo,_,l,h⟩ := Line.checked scan hj
  have low : (a.band n).lo < a.path n z (j+1) :=
    Nat.lt_add_of_pos_right (by rw [Line.shift]; exact Nat.add_pos_right _ (pos.trans_le lo))
  apply Lane.center ready.1 (inside ok hj) low (rn _)
  let f := a.line n z
  have e : f.u = spacing (a.band n) := by simp only [f,line]; split <;> rfl
  have le : (2:ℝ)*((f.ticks j:ℝ)*f.u) < (f.low j:ℝ) + f.u := by exact_mod_cast l
  have he : (f.high j:ℝ) < 2*((f.ticks j:ℝ)*f.u) + f.u := by exact_mod_cast h
  have b := bound ok hj hg (rn x)
  have left := le.trans_le (add_le_add_right b.1 _)
  have right := b.2.trans_lt he
  rw [e,← size_eq sz,← mul_assoc (f.ticks j : ℝ) _ (scale Q : ℝ),
    ← mul_assoc 2 _ (scale Q : ℝ),← add_mul] at left right
  have p := lt_of_mul_lt_mul_right left (XorGrid.pos Q).le
  have q := lt_of_mul_lt_mul_right right (XorGrid.pos Q).le
  have s := position ok hj
  rw [Line.shift,Nat.cast_add,add_mul,← add_assoc,← position ok hj.le] at s
  unfold f at p q
  unfold Band.orient at p q s
  split_ifs at p q s <;> rw [abs_lt] <;> constructor <;> linarith

end Strip

/-- Only the length and five pairs of increment limits are supplied.
The path is reconstructed by rounding the enclosed gradient at each index. -/
structure Window where
  count : ℕ
  lo : Five ℕ
  hi : Five ℕ

namespace Window
def strips (w : Window) (p : Point) :=
  XorGrid.zip (fun f h => f h) (XorGrid.zip Strip.mk p w.lo) w.hi
def inputs (w : Window) (p : Point) :=
  XorGrid.map (fun a => a.input w.count) (w.strips p)
def check (w : Window) (p : Point) : Bool :=
  decide (0 < w.count) && all (XorGrid.zip (fun a => a.check w.count)
    (w.strips p) (slopes (w.inputs p)))
def path (w : Window) (p : Point) (j : ℕ) : Point :=
  XorGrid.zip (fun a z => a.path w.count z j) (w.strips p) (slopes (w.inputs p))

variable {w : Window} {p : Point} {j : ℕ}

private theorem same {a b c d e f g h i j : ℕ} (p : a = f) (q : b = g)
    (r : c = h) (s : d = i) (t : e = j) :
    (Five.mk a b c d e) = Five.mk f g h i j := by rw [p,q,r,s,t]

theorem start (w : Window) (p : Point) : w.path p 0 = p := by
  simp [path,strips,XorGrid.zip,Strip.path,Line.shift]

theorem step {R : ℝ → Binary64.Word} (rn : ∀ x, Binary64Step.NearestEven x (R x))
    (ok : w.check p = true) (lt : j < w.count) :
    train R (seven (w.path p j)) = seven (w.path p (j+1)) := by
  simp only [check,all,XorGrid.zip,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨⟨⟨d,w₁⟩,b⟩,v⟩,c⟩ := ok
  have inputs : Tracks j (w.inputs p) (model (seven (w.path p j))) := by
    refine ⟨?_,?_,Strip.tracks b lt.le,Strip.tracks v lt.le,Strip.tracks c lt.le⟩
    · intro i; fin_cases i <;> exact Strip.tracks d lt.le
    · intro i; fin_cases i <;> exact Strip.tracks w₁ lt.le
  obtain ⟨gd,gw,gb,gv,gc⟩ := slopes_sound inputs
  rw [XorTerminal.seven_step]
  apply congrArg seven
  exact same (Strip.step rn d lt (gd 0)) (Strip.step rn w₁ lt (gw 0))
    (Strip.step rn b lt gb) (Strip.step rn v lt gv) (Strip.step rn c lt gc)

theorem replay (ok : w.check p = true) {initial : SigmoidXorTraining.State} {n : ℕ}
    (entry : run initial n = seven p) (hj : j ≤ w.count) :
    run initial (n+j) = seven (w.path p j) := by
  induction j with
  | zero => rw [Nat.add_zero,start,entry]
  | succ i ih =>
    rw [Nat.add_succ,run,ih (Nat.le_of_succ_le hj),step roundWord_spec ok hj]

end Window
end GeneralizedIntervalArithmetic.XorShort
