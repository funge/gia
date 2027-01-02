import XorQuadratic

namespace GeneralizedIntervalArithmetic.XorQuadratic
open XorTerminal (Band val run roundWord roundWord_spec update train model)
open XorShort (sized spacing covers gradientBand size_eq)
open XorGrid (I Five Enc pt scale seven all)
open XorFast (Q coord)
open XorBlocks (Point Lane)
open Binary64 (Word)
open Binary64Step (NearestEven)

structure Fit where
  base : I
  rate : ℤ
  quad : ℤ
  deriving Lean.ToExpr

def Fit.form {n : ℕ} (a : Fit) : Form n := ⟨a.base,pt a.rate,pt a.quad⟩

def offset (n i : ℕ) : ℤ := (i:ℤ) - n/2

-- At a single signed index, multiply by j with the correct orientation.
def scaleBy (a : I) (j : ℤ) : I :=
  if j < 0 then (j*a.2,j*a.1) else (j*a.1,j*a.2)

def Form.eval {n : ℕ} (a : Form n) (j : ℤ) :=
  XorGrid.add a.base (scaleBy (XorGrid.add a.rate (scaleBy a.quad j)) j)

structure Channel (n : ℕ) where
  b : Band
  a : Fit
  z : Form n

namespace Channel
variable {n : ℕ}
def setup (c : Channel n) :=
  let g := c.z.range
  decide (c.b.ready ∧ sized c.b) && covers (gradientBand g) g

def disp (b : Band) (k : ℕ) : ℤ :=
  let d : ℤ := (k*spacing b : ℕ)
  if b.neg then -d else d

def residual (c : Channel n) (j : ℤ) (w : Word) :=
  coord Q c.b.lo + disp c.b (w-c.b.lo) - j*(c.a.rate+j*c.a.quad)

def check (c : Channel n) (j : ℤ) (w r : Word) : Bool :=
  let x := c.residual j w
  let g := c.z.eval j
  let e : ℤ := spacing (gradientBand c.z.range)
  let u : ℤ := spacing c.b
  let d := 2*disp c.b (r-w)
  decide (c.b.lo ≤ w ∧ w < r ∧ r ≤ c.b.hi ∧ c.a.base.1 ≤ x ∧ x ≤ c.a.base.2 ∧
    -u < d + g.1 - e ∧ d + g.2 + e < u)

end Channel

private theorem scaled {i : I} {x : ℝ} (h : Enc Q i x) (j : ℤ) :
    Enc Q (scaleBy i j) (j*x) := by
  unfold scaleBy Enc
  rw [mul_assoc]
  split
  · rename_i neg
    have hj : (j:ℝ) ≤ 0 := by exact_mod_cast neg.le
    simpa only [Int.cast_mul] using And.intro (mul_le_mul_of_nonpos_left h.2 hj)
      (mul_le_mul_of_nonpos_left h.1 hj)
  · rename_i nn
    have hj : (0:ℝ) ≤ j := by exact_mod_cast le_of_not_gt nn
    simpa only [Int.cast_mul] using And.intro (mul_le_mul_of_nonneg_left h.1 hj)
      (mul_le_mul_of_nonneg_left h.2 hj)

theorem Form.Holds.atIndex {n : ℕ} {j : ℤ} {a : Form n} {x : ℝ}
    (h : Holds j a x) : Enc Q (a.eval j) x := by
  obtain ⟨_,c,d,e,u,v,w,rfl⟩ := h
  exact XorGrid.plus u (scaled (XorGrid.plus v (scaled w j)) j)

namespace Channel
variable {n : ℕ} {c : Channel n} {j : ℤ} {w r : Word}

private theorem position (ready : c.b.ready) (sz : sized c.b) (hw : c.b.has w) :
    val w * scale Q = (coord Q c.b.lo:ℝ) + (disp c.b (w-c.b.lo):ℝ) := by
  have e := Lane.offset ready.1 (w-c.b.lo) (by rw [Nat.add_sub_of_le hw.1]; exact hw.2)
  rw [Nat.add_sub_of_le hw.1] at e
  have base := (XorGrid.grid_sound ready.2.1).2
  have s : val c.b.lo * scale Q = (coord Q c.b.lo:ℝ) := by
    rw [XorFast.coord_eq]
    exact le_antisymm base.2 base.1
  unfold Band.orient at e
  cases hn : c.b.neg <;>
    simp only [disp,hn,Bool.false_eq_true,↓reduceIte,Int.cast_natCast,Int.cast_neg,
      Nat.cast_mul,Int.cast_mul] at e ⊢
  · rw [e,add_mul,s,mul_assoc,size_eq sz]
  · rw [show val w = val c.b.lo - (↑(w-c.b.lo:ℕ):ℝ)*c.b.unit by linarith,
      sub_mul,s,mul_assoc,size_eq sz,sub_eq_add_neg]

theorem tracks (ok : c.setup = true) (h : c.check j w r = true)
    (hj : Enc Q (Form.span n) j) : Form.Holds j (c.a.form : Form n) (val w) := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨l,lt,u,lo,hi,_⟩ := h
  have pos := position (c:=c) (w:=w) ok.1.1 ok.1.2 ⟨l,lt.le.trans u⟩
  have hbase : Enc Q c.a.base (val w - j*(XorGrid.val Q c.a.rate + j*XorGrid.val Q c.a.quad)) := by
    have e : (c.residual j w:ℝ) =
        (val w - j*(XorGrid.val Q c.a.rate + j*XorGrid.val Q c.a.quad)) * scale Q := by
      rw [sub_mul,pos,mul_assoc,add_mul,mul_assoc]
      unfold residual XorGrid.val
      simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,div_mul_cancel₀ _ (XorGrid.pos Q).ne']
    exact ⟨(Int.cast_le.mpr lo).trans e.le,e.ge.trans (Int.cast_le.mpr hi)⟩
  exact ⟨hj,_,_,_,hbase,XorGrid.point Q c.a.rate,XorGrid.point Q c.a.quad,sub_add_cancel _ _ |>.symm⟩

private theorem delta (ready : c.b.ready) (sz : sized c.b)
    (hw : c.b.has w) (hr : c.b.has r) (lt : w < r) :
    (val r - val w) * scale Q = (disp c.b (r-w):ℝ) := by
  rw [sub_mul,position (c:=c) ready sz hr,position (c:=c) ready sz hw]
  have e : (r-c.b.lo:ℕ) = r-w+(w-c.b.lo) := (Nat.sub_add_sub_cancel lt.le hw.1).symm
  unfold disp
  rw [e,Nat.add_mul]
  split <;> push_cast <;> ring

theorem step {R : ℝ → Word} (rn : ∀ x, NearestEven x (R x))
    (ok : c.setup = true) (h : c.check j w r = true)
    {x : ℝ} (hg : Form.Holds j c.z x) : update R w x = r := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨l,lt,u,_,_,a,b⟩ := h
  obtain ⟨⟨ready,sz⟩,cov⟩ := ok
  have hw : c.b.has r := ⟨l.trans lt.le,u⟩
  have shift := delta (c:=c) ready sz ⟨l,lt.le.trans u⟩ hw lt
  have err := abs_le.mp (XorShort.error cov hg.enclose (rn x))
  have g := hg.atIndex
  have lo : -(spacing c.b:ℝ) < 2*(disp c.b (r-w):ℝ) + (c.z.eval j).1 -
      (spacing (gradientBand c.z.range):ℝ) := by exact_mod_cast a
  have hi : 2*(disp c.b (r-w):ℝ) + (c.z.eval j).2 +
      (spacing (gradientBand c.z.range):ℝ) < (spacing c.b:ℝ) := by exact_mod_cast b
  apply Lane.center ready.1 hw (l.trans_lt lt) (rn _)
  rw [abs_lt]
  rw [← size_eq sz,← shift] at lo hi
  constructor <;> apply lt_of_mul_lt_mul_right _ (XorGrid.pos Q).le <;>
    linarith only [lo,hi,err.1,err.2,g.1,g.2]

end Channel

def channels (p q : Point) (f : Five Fit) (n : ℕ) :=
  let m : Five (Form n) := XorGrid.map Fit.form f
  let bands := XorGrid.zip (fun l h => Band.mk l h (decide (2^63 ≤ l)) (Binary64.exponent l)) p q
  XorGrid.zip (fun a g => a g) (XorGrid.zip (Channel.mk (n:=n)) bands f) (slopes m)

def test {n : ℕ} (cs : Five (Channel n)) (i : ℕ) (p r : Point) :=
  all (XorGrid.zip (fun a t => a t)
      (XorGrid.zip (fun c w => c.check (offset n i) w) cs p) r)

def scan {n : ℕ} (cs : Five (Channel n)) : List Point → ℕ → Point → Point → Bool
  | [],i,p,q => decide (i = n ∧ p = q)
  | r::rs,i,p,q =>
    test cs i p r &&
    scan cs rs (i+1) r q

def check (p q : Point) (n : ℕ) (f : Five Fit) (qs : List Point) : Bool :=
  let cs := channels p q f n
  decide (0 < n) && all (XorGrid.map Channel.setup cs) && scan cs qs 0 p q

variable {p q r : Point} {n i : ℕ} {f : Five Fit} {xs : List Point}

private theorem span (h : i < n) : Enc Q (Form.span n) (offset n i) := by
  have l : -((n/2:ℕ):ℤ) ≤ offset n i := by unfold offset; omega
  have u : offset n i ≤ ((n/2:ℕ):ℤ) := by unfold offset; omega
  simp only [Form.span,Enc,Int.cast_neg,Int.cast_natCast,Nat.cast_mul,Int.cast_mul,
    ← neg_mul]
  exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast l) (XorGrid.pos Q).le,
    mul_le_mul_of_nonneg_right (by simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr u) (XorGrid.pos Q).le⟩

private theorem same {a b c d e f g h i j : ℕ} (p : a = f) (q : b = g)
    (r : c = h) (s : d = i) (t : e = j) :
    Five.mk a b c d e = Five.mk f g h i j := by rw [p,q,r,s,t]

theorem step {R : ℝ → Word} (rn : ∀ x, NearestEven x (R x))
    {s : Point} (setup : all (XorGrid.map Channel.setup (channels p q f n)) = true)
    (lt : i < n) (h : test (channels p q f n) i s r = true) :
    train R (seven s) = seven r := by
  simp only [test,all,XorGrid.map,XorGrid.zip,Bool.and_eq_true] at setup h
  obtain ⟨⟨⟨⟨d,w⟩,b⟩,v⟩,c⟩ := setup
  obtain ⟨⟨⟨⟨D,W⟩,B⟩,V⟩,C⟩ := h
  have t : Tracks (offset n i) (XorGrid.map Fit.form f : Five (Form n)) (model (seven s)) := by
    refine ⟨?_,?_,Channel.tracks b B (span lt),Channel.tracks v V (span lt),
      Channel.tracks c C (span lt)⟩
    · intro k; fin_cases k <;> exact Channel.tracks d D (span lt)
    · intro k; fin_cases k <;> exact Channel.tracks w W (span lt)
  obtain ⟨gd,gw,gb,gv,gc⟩ := slopes_sound t
  rw [XorTerminal.seven_step]
  apply congrArg seven
  exact same (Channel.step rn d D (gd 0)) (Channel.step rn w W (gw 0))
    (Channel.step rn b B gb) (Channel.step rn v V gv) (Channel.step rn c C gc)

private theorem length {cs : Five (Channel n)} (h : scan cs xs i p q = true) :
    i + xs.length = n := by
  induction xs generalizing i p with
  | nil => exact (of_decide_eq_true (show decide (i = n ∧ p = q) = true from h)).1
  | cons x xs ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [List.length_cons,Nat.add_comm xs.length,← Nat.add_assoc]
    exact ih h.2

open SigmoidXorTraining (State)
private theorem follow {s : Point} (setup : all (XorGrid.map Channel.setup (channels p q f n)) = true)
    (h : scan (channels p q f n) xs i s q = true)
    {initial : State} {k : ℕ} (entry : run initial k = seven s) :
    run initial (k+xs.length) = seven q ∧
      ∀ j < xs.length, run initial (k+j+1) = seven (xs.getD j q) := by
  induction xs generalizing i s k with
  | nil =>
    rw [scan,decide_eq_true_eq] at h
    simp [entry,h.2]
  | cons x xs ih =>
    have e := length h
    rw [List.length_cons] at e
    rw [scan,Bool.and_eq_true] at h
    have next : run initial (k+1) = seven x := by
      rw [run,entry]
      exact step roundWord_spec setup (i:=i) (by omega) h.1
    obtain ⟨last,inside⟩ := ih h.2 next
    constructor
    · rw [List.length_cons, Nat.add_comm xs.length,← Nat.add_assoc]
      exact last
    · rintro (_|j) hj
      · exact next
      · rw [show k+j.succ = k+1+j by omega]
        exact inside j (Nat.lt_of_succ_lt_succ hj)

/-- A checked list proves every intermediate word vector and the endpoint.
The checker reconstructs gradient enclosures from the proposed fits. -/
theorem replay (ok : check p q n f xs = true) {initial : State} {k : ℕ}
    (entry : run initial k = seven p) :
    run initial (k+n) = seven q ∧
      ∀ j < n, run initial (k+j+1) = seven (xs.getD j q) := by
  simp only [check,Bool.and_eq_true] at ok
  have len := length ok.2
  rw [Nat.zero_add] at len
  rw [← len]
  exact follow ok.1.2 ok.2 entry

-- Interpolate at the endpoints and center. Store the observed range of
-- residuals on the actual inputs. The kernel checks every residual.
def fitOne (xs : List ℤ) (n : ℕ) : Fit := Id.run do
  let m : ℤ := (n/2:ℕ)
  let l := xs.getD 0 0
  let c := xs.getD (n/2) l
  let h := xs.getD n c
  let d := (h-l)/(2*m)
  let e := (l+h-2*c)/(2*m*m)
  let mut lo := c
  let mut hi := c
  for (x,i) in (xs.take n).zipIdx do
    let j := offset n i
    let r := x - j*(d+j*e)
    lo := min lo r
    hi := max hi r
  return ⟨(lo,hi),d,e⟩

def fit (p : Point) (qs : List Point) :=
  let f := fun proj : Point → Word => fitOne ((p::qs).map fun w => coord Q (proj w)) qs.length
  Five.mk (f Five.d) (f Five.w) (f Five.b) (f Five.v) (f Five.c)

end GeneralizedIntervalArithmetic.XorQuadratic
