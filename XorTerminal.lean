import XorTerminalRound
import XorRounding

namespace GeneralizedIntervalArithmetic.XorTerminal
open Binary64 (Word)
open Binary64Step (NearestEven value)
open XorGrid (Five I Enc Covers seven scale)
open XorFast (Q evalBatch)
open SigmoidXorBatch (X Y)
open SigmoidXorStep (read)
open SigmoidBatch (grad)
open SigmoidXorTraining (State)

-- Signed binary64 words, ordered by increasing magnitude. These are the
-- endpoints of the fine replay's terminal rectangle in ROUNDING.md.
def D : Band := ⟨13852959658775813225,13852959658776284235,true,1027⟩
def W : Band := ⟨13847238814692041698,13847238814692113743,true,1026⟩
def B : Band := ⟨4618434353757545650,4618434353758042506,false,1025⟩
def V : Band := ⟨13857562715347672109,13857562715348103029,true,1028⟩
def C : Band := ⟨4631876177234709042,4631876177235064060,false,1028⟩

namespace Band
def top (a : Band) := XorGrid.pt (XorGrid.coord Q a.hi)
def box (a : Band) : I :=
  let l := XorGrid.coord Q a.lo
  let h := XorGrid.coord Q a.hi
  if a.neg then (h,l) else (l,h)

def ready (a : Band) : Prop :=
  a.good ∧ XorGrid.onGrid Q a.lo = true ∧ XorGrid.onGrid Q a.hi = true
instance (a : Band) : Decidable a.ready := by unfold ready; infer_instance

-- For the rounded gradient, use a representable cap of twice the
-- spacing, or its strict version just below one spacing.
def cap (a : Band) (strict : Bool) : Word :=
  let u := (if a.neg then 0 else 2^63) + (a.exp-52)*2^52
  if strict then u-1 else u+2^52

def test (a : Band) (strict : Bool) (g : I) :=
  let u := a.cap strict
  let x := value u
  let m := if a.neg then x else -x
  Binary64Key.finite u && decide (m ≤ 2 * a.unit ∧ (strict = true → m < a.unit)) &&
    if a.neg then decide (0 ≤ g.1 ∧ (g.2:ℚ) ≤ x * scale Q)
    else decide ((x * scale Q : ℚ) ≤ g.1 ∧ g.2 ≤ 0)
end Band

def box : Five I := ⟨D.box,W.box,B.box,V.box,C.box⟩
def slopes (x : Five I) := (evalBatch Q x).2

set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

theorem bands : D.ready ∧ W.ready ∧ B.ready ∧ V.ready ∧ C.ready := by decide +kernel

theorem interior :
    D.test false (slopes box).d = true ∧ W.test true (slopes box).w = true ∧
    B.test true (slopes box).b = true ∧ V.test false (slopes box).v = true ∧
    C.test false (slopes box).c = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem faces :
    D.test true (slopes {box with d := D.top}).d = true ∧
    V.test true (slopes {box with v := V.top}).v = true ∧
    C.test true (slopes {box with c := C.top}).c = true := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

namespace Band
variable {a : Band} {w : Word} {R : ℝ → Word} {g : ℝ}

theorem contains (ha : a.ready) (hw : a.has w) : Enc Q a.box (val w) := by
  have l := (XorGrid.grid_sound ha.2.1).2
  have u := (XorGrid.grid_sound ha.2.2).2
  have h₀ : a.lo ≤ w ∧ w ≤ a.hi+1 := ⟨hw.1,Nat.le_succ_of_le hw.2⟩
  have hw' := valid ha.1 h₀
  have p := positive ha.1 h₀
  have a₀ := (compare ha.1 ⟨le_rfl,Nat.le_succ_of_le ha.1.1⟩ hw' p).1.mpr hw.1
  have a₁ := (compare ha.1 ⟨ha.1.1,Nat.le_succ _⟩ hw' p).2.mpr hw.2
  change Enc Q _ (val a.lo) at l
  change Enc Q _ (val a.hi) at u
  cases hn : a.neg <;> simp only [box,orient,hn,Bool.false_eq_true,↓reduceIte,
    neg_le_neg_iff,Enc,XorGrid.pt] at l u a₀ a₁ ⊢
  · exact ⟨l.1.trans (mul_le_mul_of_nonneg_right a₀ (XorGrid.pos Q).le),
      (mul_le_mul_of_nonneg_right a₁ (XorGrid.pos Q).le).trans u.2⟩
  · exact ⟨u.1.trans (mul_le_mul_of_nonneg_right a₁ (XorGrid.pos Q).le),
      (mul_le_mul_of_nonneg_right a₀ (XorGrid.pos Q).le).trans l.2⟩

theorem checked (hR : ∀ x, NearestEven x (R x)) (ha : a.ready) (hw : a.has w)
    {i : I} {strict : Bool} (test : a.test strict i = true) (hg : Enc Q i g) :
    w ≤ update R w g ∧ update R w g ≤ w+1 ∧ (strict = true → update R w g = w) := by
  simp only [Band.test,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨fin,lim,tight⟩,bounds⟩ := test
  have capGood := (valid_iff _).mpr fin
  let u := a.cap strict
  have safe : -(2*(a.unit:ℝ)) ≤ a.orient (val u) ∧
      (strict = true → -(a.unit:ℝ) < a.orient (val u)) := by
    have lim' : (↑(if a.neg then value u else -value u) : ℝ) ≤ 2 * (a.unit:ℝ) := by
      exact_mod_cast lim
    have tight' (e : strict = true) :
        (↑(if a.neg then value u else -value u) : ℝ) < a.unit := by exact_mod_cast tight e
    cases hn : a.neg <;> simp only [orient,hn,Bool.false_eq_true,↓reduceIte,Rat.cast_neg,val]
      at lim' tight' ⊢ <;> exact ⟨by linarith,fun e => by linarith [tight' e]⟩
  have limits : a.orient (val u) ≤ a.orient g ∧ a.orient g ≤ 0 := by
    cases hn : a.neg <;> simp only [orient,hn,Bool.false_eq_true,↓reduceIte,neg_le_neg_iff,
      neg_nonpos,decide_eq_true_eq] at bounds ⊢
    · have l : val u * scale Q ≤ (i.1:ℝ) := by unfold val; exact_mod_cast bounds.1
      have h : (i.2:ℝ) ≤ 0 := by exact_mod_cast bounds.2
      exact ⟨le_of_mul_le_mul_right (l.trans hg.1) (XorGrid.pos Q),
        le_of_mul_le_mul_right (by rw [zero_mul]; exact hg.2.trans h) (XorGrid.pos Q)⟩
    · have l : (0:ℝ) ≤ i.1 := by exact_mod_cast bounds.1
      have h : (i.2:ℝ) ≤ val u * scale Q := by unfold val; exact_mod_cast bounds.2
      exact ⟨le_of_mul_le_mul_right (hg.2.trans h) (XorGrid.pos Q),
        le_of_mul_le_mul_right (by rw [zero_mul]; exact l.trans hg.1) (XorGrid.pos Q)⟩
  obtain ⟨lower,upper⟩ := gradient hR capGood limits
  obtain ⟨l,h,e⟩ := motion hR ha.1 hw (safe.1.trans lower) upper
  exact ⟨l,h,fun eq => e ((safe.2 eq).trans_le lower)⟩

theorem trapped (hR : ∀ x, NearestEven x (R x)) (ha : a.ready) (hw : a.has w)
    {i j : I} (full : a.test false i = true) (face : a.test true j = true)
    (hg : Enc Q i g) (hf : w = a.hi → Enc Q j g) :
    a.has (update R w g) ∧ w ≤ update R w g := by
  obtain ⟨l,h,_⟩ := checked hR ha hw full hg
  refine ⟨⟨hw.1.trans l,?_⟩,l⟩
  rcases hw.2.eq_or_lt with e|lt
  · rw [(checked hR ha hw face (hf e)).2.2 rfl,e]
  · exact h.trans (Nat.succ_le_of_lt lt)
end Band

/-- The two direct weights share d, the two hidden weights share w. -/
def Inside (p : Five Word) : Prop :=
  D.has p.d ∧ W.has p.w ∧ B.has p.b ∧ V.has p.v ∧ C.has p.c

def InBox (s : State) := ∃ p, Inside p ∧ s = seven p

noncomputable section

def model (s : State) := SigmoidGradient.real (SigmoidXorTraining.params s)
def batch (s : State) := grad .sum X Y (model s)

/-- All seven components use the same old network. No symmetry assumption
is made by the update function. -/
def train (R : ℝ → Word) (s : State) : State :=
  fun i => update R (s i) (read (batch s) i)

def advance (R : ℝ → Word) (p : Five Word) : Five Word :=
  let g := batch (seven p)
  ⟨update R p.d (g.1 0),update R p.w (g.2.1 0 0),update R p.b (g.2.2.1 0),
    update R p.v (g.2.2.2.1 0),update R p.c g.2.2.2.2⟩

private theorem symmetric (p : Five Word) :
    (batch (seven p)).1 0 = (batch (seven p)).1 1 ∧
    (batch (seven p)).2.1 0 0 = (batch (seven p)).2.1 0 1 := by
  let x : XorOrbit.State := ⟨-val p.v,val p.c,-val p.d,val p.b,-val p.w⟩
  have same : x.point = model (seven p) := by
    ext i j <;> try fin_cases i
    all_goals try fin_cases j
    all_goals (simp only [x,XorOrbit.State.point,Function.const_apply,neg_neg]; rfl)
  have up := x.update
  rw [SigmoidStep.step,same] at up
  let g := batch (seven p)
  have d (i : Fin 2) : -x.next.d = -x.d - 1/2 * g.1 i := by
    have h := congrArg (fun q => q.1 i) up
    change -x.next.d = (model (seven p)).1 i - 1/2 * g.1 i at h
    rw [← same] at h
    exact h
  have w (i : Fin 2) : -x.next.w = -x.w - 1/2 * g.2.1 0 i := by
    have h := congrArg (fun q => q.2.1 0 i) up
    change -x.next.w = (model (seven p)).2.1 0 i - 1/2 * g.2.1 0 i at h
    rw [← same] at h
    exact h
  change g.1 0 = g.1 1 ∧ g.2.1 0 0 = g.2.1 0 1
  exact ⟨by linarith [d 0,d 1],by linarith [w 0,w 1]⟩

theorem seven_step (R : ℝ → Word) (p : Five Word) :
    train R (seven p) = seven (advance R p) := by
  obtain ⟨hd,hw⟩ := symmetric p
  funext i
  fin_cases i
  · rfl
  · exact congrArg (update R p.d) hd.symm
  · rfl
  · exact congrArg (update R p.w) hw.symm
  · rfl
  · rfl
  · rfl

private theorem covers {p : Five Word} (hp : Inside p) :
    Covers Q box (model (seven p)) := by
  obtain ⟨d,w,b,v,c⟩ := hp
  obtain ⟨hd,hw,hb,hv,hc⟩ := bands
  refine ⟨?_,?_,Band.contains hb b,Band.contains hv v,Band.contains hc c⟩
  · intro i; fin_cases i <;> exact Band.contains hd d
  · intro i; fin_cases i <;> exact Band.contains hw w

theorem invariant {R : ℝ → Word} (hr : ∀ x, NearestEven x (R x))
    {p : Five Word} (hp : Inside p) :
    let q := advance R p
    Inside q ∧ p.d ≤ q.d ∧ p.w = q.w ∧ p.b = q.b ∧ p.v ≤ q.v ∧ p.c ≤ q.c := by
  have cov := covers hp
  obtain ⟨d,w,b,v,c⟩ := hp
  obtain ⟨hd,hw,hb,hv,hc⟩ := bands
  obtain ⟨gd,gw,gb,gv,gc⟩ := (XorFast.batch cov).2
  obtain ⟨ad,aw,ab,av,ac⟩ := cov
  obtain ⟨td,tw,tb,tv,tc⟩ := interior
  obtain ⟨fd,fv,fc⟩ := faces
  have dd := Band.trapped hr hd d td fd (gd 0) (by
    intro e
    have cov : Covers Q {box with d := D.top} (model (seven p)) := by
      refine ⟨?_,aw,ab,av,ac⟩
      intro i
      have eq : val p.d = val D.hi := congrArg val e
      fin_cases i <;> change Enc Q D.top (val p.d) <;> rw [eq] <;> exact (XorGrid.grid_sound hd.2.2).2
    exact (XorFast.batch cov).2.1 0)
  have vv := Band.trapped hr hv v tv fv gv (by
    intro e
    have cov : Covers Q {box with v := V.top} (model (seven p)) := by
      refine ⟨ad,aw,ab,?_,ac⟩
      change Enc Q V.top (val p.v)
      rw [e]; exact (XorGrid.grid_sound hv.2.2).2
    exact (XorFast.batch cov).2.2.2.2.1)
  have cc := Band.trapped hr hc c tc fc gc (by
    intro e
    have cov : Covers Q {box with c := C.top} (model (seven p)) := by
      refine ⟨ad,aw,ab,av,?_⟩
      change Enc Q C.top (val p.c)
      rw [e]; exact (XorGrid.grid_sound hc.2.2).2
    exact (XorFast.batch cov).2.2.2.2.2)
  have ww := (Band.checked hr hw w tw (gw 0)).2.2 rfl
  have bb := (Band.checked hr hb b tb gb).2.2 rfl
  exact ⟨⟨dd.1,(congrArg W.has ww).mpr w,(congrArg B.has bb).mpr b,vv.1,cc.1⟩,dd.2,ww.symm,bb.symm,vv.2,cc.2⟩

/-- Count the direct weights once since they move together. -/
def rank (s : State) := (s 0 - D.lo) + (s 5 - V.lo) + (s 6 - C.lo)
def budget := (D.hi - D.lo) + (V.hi - V.lo) + (C.hi - C.lo)

theorem budget_eq : budget = 1256948 := by decide

theorem bounded {s : State} (h : InBox s) : rank s ≤ budget := by
  obtain ⟨p,⟨d,_,_,v,c⟩,rfl⟩ := h
  exact Nat.add_le_add (Nat.add_le_add (Nat.sub_le_sub_right d.2 _)
    (Nat.sub_le_sub_right v.2 _)) (Nat.sub_le_sub_right c.2 _)

theorem progress {R : ℝ → Word} (hr : ∀ x, NearestEven x (R x))
    {s : State} (h : InBox s) :
    InBox (train R s) ∧ (train R s ≠ s → rank s < rank (train R s)) := by
  obtain ⟨p,hp,rfl⟩ := h
  rw [seven_step]
  obtain ⟨hq,d,w,b,v,c⟩ := invariant hr hp
  refine ⟨⟨_,hq,rfl⟩,?_⟩
  intro ne
  have diff : advance R p ≠ p := fun e => ne (congrArg seven e)
  have change : p.d ≠ (advance R p).d ∨ p.v ≠ (advance R p).v ∨ p.c ≠ (advance R p).c := by
    by_contra! eq
    apply diff
    conv => rhs; change Five.mk p.d p.w p.b p.v p.c
    rw [eq.1,w,b,eq.2.1,eq.2.2]
  have arithmetic (i j k x y z l m n : ℕ) (a : l ≤ i) (b : m ≤ j) (c : n ≤ k)
      (u : i ≤ x) (v : j ≤ y) (w : k ≤ z) (e : i ≠ x ∨ j ≠ y ∨ k ≠ z) :
      i-l+(j-m)+(k-n) < x-l+(y-m)+(z-n) := by omega
  change p.d - D.lo + (p.v - V.lo) + (p.c - C.lo) <
    (advance R p).d - D.lo + ((advance R p).v - V.lo) + ((advance R p).c - C.lo)
  exact arithmetic _ _ _ _ _ _ _ _ _ hp.1.1 hp.2.2.2.1.1 hp.2.2.2.2.1 d v c change

/-- From any entry time, all seven binary64 words become permanently
constant within the sum of the three moving widths. No path to the
entry state or subsequent sign and displacement bounds are assumed. -/
theorem after_entry {R : ℝ → Word} (hr : ∀ x, NearestEven x (R x))
    (s : ℕ → State) (n : ℕ) (entry : InBox (s n))
    (steps : ∀ j ≥ n, s (j+1) = train R (s j)) :
    (∀ j ≥ n, InBox (s j)) ∧
    ∃ k, n ≤ k ∧ k ≤ n + 1256948 ∧ ∀ j ≥ k, s j = s k := by
  have inside (j) (hj : n ≤ j) : InBox (s j) := by
    induction j, hj using Nat.le_induction with
    | base => exact entry
    | succ j hj ih =>
      rw [steps j hj]
      exact (progress hr ih).1
  let t := fun i => s (n+i)
  have st (i : ℕ) : t (i+1) = train R (t i) := steps _ (Nat.le_add_right _ _)
  have rises (i : ℕ) : t (i+1) ≠ t i → rank (t i) < rank (t (i+1)) := by
    rw [st]
    exact (progress hr (inside _ (Nat.le_add_right n i))).2
  obtain ⟨k,hk,frozen⟩ := XorRounding.settle t (train R) rank budget st
    (fun i => bounded (inside _ (Nat.le_add_right n i))) rises
  rw [budget_eq] at hk
  refine ⟨inside,n+k,by omega,by omega,?_⟩
  intro j hj
  have eq := frozen (j-n) (by omega)
  unfold t at eq
  rwa [Nat.add_sub_of_le (by omega : n ≤ j)] at eq

def run (initial : State) : ℕ → State
  | 0 => initial
  | j+1 => train roundWord (run initial j)

theorem stationary {initial : State} (entry : InBox initial) :
    ∃ k ≤ 1256948, ∀ j ≥ k, run initial j = run initial k := by
  obtain ⟨k,_,hk,stop⟩ := (after_entry roundWord_spec (run initial) 0 entry
    (fun _ _ => rfl)).2
  exact ⟨k,by omega,stop⟩

/-- This milestone starts at the externally enclosed step. Membership at
that step is the sole trajectory hypothesis for the historical run. -/
theorem historical (entry : InBox (run SigmoidXorTraining.start 484879742938159)) :
    ∃ k, 484879742938159 ≤ k ∧ k ≤ 484879744195107 ∧
      ∀ j ≥ k, run SigmoidXorTraining.start j = run SigmoidXorTraining.start k :=
  (after_entry roundWord_spec (run SigmoidXorTraining.start) 484879742938159
    entry (fun _ _ => rfl)).2

theorem nonzero {s : State} (hs : InBox s) (i : Fin 7) : val (s i) ≠ 0 := by
  have nz {a : Band} {w : Word} (ha : a.ready) (hw : a.has w) : val w ≠ 0 := by
    have h := Band.positive ha.1 (w:=w) ⟨hw.1,Nat.le_succ_of_le hw.2⟩
    intro e
    simp [e,Band.orient] at h
  obtain ⟨p,⟨d,w,b,v,c⟩,rfl⟩ := hs
  obtain ⟨hd,hw,hb,hv,hc⟩ := bands
  fin_cases i
  · exact nz hd d
  · exact nz hd d
  · exact nz hw w
  · exact nz hw w
  · exact nz hb b
  · exact nz hv v
  · exact nz hc c

/-- An implementation may choose its own witnesses at each index. -/
def Rounded (s t : State) : Prop :=
  ∀ i, ∃ g, NearestEven (read (batch s) i) g ∧ NearestEven (val (s i) - val g/2) (t i)

theorem of_trace {s t : State} (tr : Fin 7 → Binary64Step.Trace)
    (h : ∀ i, (tr i).initial = s i ∧ (tr i).updated = t i ∧
      Binary64Step.ValidEven (read (model s) i) (read (batch s) i) (tr i)) :
    Rounded s t := by
  intro i
  obtain ⟨old,new,_,gh,_,last⟩ := h i
  refine ⟨(tr i).gradient,⟨gh.1,?_⟩,?_⟩
  · intro v y hv ne
    have lt := gh.2 v y hv ne
    exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  · rw [old,new,one_div,inv_mul_eq_div] at last
    exact last

theorem agrees {s t : State} (hs : InBox s) (ht : Rounded s t) :
    t = train roundWord s := by
  funext i
  obtain ⟨g,hg,hu⟩ := ht i
  rw [unique_value hg (roundWord_spec _)] at hu
  exact unique_word hu (roundWord_spec _) (nonzero (progress roundWord_spec hs).1 i)

/-- The same deadline holds for arbitrary traces satisfying the rounding
rules. The conclusion is equality of the seven raw words. -/
theorem trace_stationary (s : ℕ → State) (n : ℕ) (entry : InBox (s n))
    (steps : ∀ j ≥ n, Rounded (s j) (s (j+1))) :
    ∃ k, n ≤ k ∧ k ≤ n + 1256948 ∧ ∀ j ≥ k, s j = s k := by
  have inside (j) (hj : n ≤ j) : InBox (s j) := by
    induction j, hj using Nat.le_induction with
    | base => exact entry
    | succ j hj ih =>
      rw [agrees ih (steps j hj)]
      exact (progress roundWord_spec ih).1
  exact (after_entry roundWord_spec s n entry
    (fun j hj => agrees (inside j hj) (steps j hj))).2

end
end GeneralizedIntervalArithmetic.XorTerminal
