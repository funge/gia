import DirectedRefinementProgram
import HardwareAffineProduct

namespace GeneralizedIntervalArithmetic.DirectedRefinement
open HardwareAddition HardwareIntervalOps
open HardwareAffine (Form hull)

variable {F : Type} {decode : F → Option ℝ} {op : Ops F Id}

structure Sound (decode : F → Option ℝ) (op : Ops F Id) : Prop where
  add : OpSound decode op.add (· + ·)
  sub : OpSound decode op.sub (· - ·)
  mul : OpSound decode op.mul (· * ·)
  mn : HardwareMultiplication.SelectSound decode op.mn min
  mx : HardwareMultiplication.SelectSound decode op.mx max
  half : Contains decode op.half (1/2)
  bubble : ∀ u ∈ Set.Icc (0:ℝ) (1/4), Contains decode op.bubble u

def Covers (decode : F → Option ℝ) (I : Form F) (a : QAffine) : Prop :=
  Contains decode I.atZero a.atZero ∧ Contains decode I.atOne a.atOne

variable {I J : Form F} {a b : QAffine} {P R : Bounds F} {d : ℕ}

theorem Covers.value (h : Covers decode I a) (t : ℝ) :
    HardwareAffine.Contains decode I t (a.value t) :=
  ⟨_, _, h.1, h.2, rfl⟩

def mid (a : QAffine) := (a.atZero + a.atOne)/2

theorem midpoint_sound (s : Sound decode op) (h : Covers decode I a)
    (hr : midpoint op I = some P) : Contains decode P (mid a) := by
  simp only [midpoint, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i U hU
  have he : ((mid a : ℚ) : ℝ) = 1/2 * a.atZero + 1/2 * a.atOne := by
    unfold mid
    push_cast
    ring
  rw [he]
  exact s.add _ _ _ _ _ hr (s.mul _ _ _ _ _ hL s.half h.1) (s.mul _ _ _ _ _ hU s.half h.2)

theorem join (s : Sound decode op) {x y : ℝ}
    (hx : Contains decode P x) (hy : Contains decode R y) :
    Contains decode (hull op.mn op.mx ⟨P,R⟩) x ∧
    Contains decode (hull op.mn op.mx ⟨P,R⟩) y := by
  obtain ⟨l,u,hl,hu,h⟩ := hx
  obtain ⟨r,v,hr,hv,g⟩ := hy
  have lo := s.mn _ _ _ _ hl hr
  have hi := s.mx _ _ _ _ hu hv
  exact ⟨⟨_,_,lo,hi,(min_le_left _ _).trans h.1,h.2.trans (le_max_left _ _)⟩,
         ⟨_,_,lo,hi,(min_le_right _ _).trans g.1,g.2.trans (le_max_right _ _)⟩⟩

/-- Reassemble a closed cover independently of how the two children
were evaluated or how much refinement each one received. -/
theorem halves_sound (s : Sound decode op)
    (left : ∀ t ∈ Set.Icc (0:ℝ) 1, Contains decode P
      ((QAffine.mk a.atZero (mid a)).value t * (QAffine.mk b.atZero (mid b)).value t))
    (right : ∀ t ∈ Set.Icc (0:ℝ) 1, Contains decode R
      ((QAffine.mk (mid a) a.atOne).value t * (QAffine.mk (mid b) b.atOne).value t))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Contains decode (hull op.mn op.mx ⟨P,R⟩) (a.value t * b.value t) := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases ht with ⟨hl,hu⟩
  by_cases h : t ≤ 1/2
  · have e (q : QAffine) : q.value t = (QAffine.mk q.atZero (mid q)).value (2*t) := by
      simp [QAffine.value, mid]
      ring
    rw [e a, e b]
    exact (join s (left (2*t) ⟨by linarith, by linarith⟩) (right 0 h0)).1
  · have e (q : QAffine) : q.value t = (QAffine.mk (mid q) q.atOne).value (2*t-1) := by
      simp [QAffine.value, mid]
      ring
    rw [e a, e b]
    exact (join s (left 0 h0) (right (2*t-1) ⟨by linarith, by linarith⟩)).2

theorem cover_sound (s : Sound decode op) (ha : Covers decode I a) (hb : Covers decode J b)
    (hr : cover op d I J = some R) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Contains decode R (a.value t * b.value t) := by
  induction d generalizing I J a b R t with
  | zero =>
    simp only [cover, Bind.bind, Pure.pure] at hr
    split at hr <;> try contradiction
    rename_i O ho
    cases Option.some.inj hr
    exact HardwareAffine.product_hull_sound s.sub s.mul s.mn s.mx s.bubble ht ho
      (ha.value t) (hb.value t)
  | succ d ih =>
    simp only [cover, Bind.bind, Pure.pure] at hr
    split at hr <;> try contradiction
    rename_i A hA
    split at hr <;> try contradiction
    rename_i B hB
    split at hr <;> try contradiction
    rename_i L hL
    split at hr <;> try contradiction
    rename_i U hU
    cases Option.some.inj hr
    have ma := midpoint_sound s ha hA
    have mb := midpoint_sound s hb hB
    have left := ih (I := ⟨I.atZero,A⟩) (J := ⟨J.atZero,B⟩)
      (a := ⟨a.atZero,mid a⟩) (b := ⟨b.atZero,mid b⟩)
      ⟨ha.1,ma⟩ ⟨hb.1,mb⟩ hL
    have right := ih (I := ⟨A,I.atOne⟩) (J := ⟨B,J.atOne⟩)
      (a := ⟨mid a,a.atOne⟩) (b := ⟨mid b,b.atOne⟩)
      ⟨ma,ha.2⟩ ⟨mb,hb.2⟩ hU
    exact halves_sound s left right t ht

theorem refine_sound (s : Sound decode op) (ha : Covers decode I a) (hb : Covers decode J b)
    (hr : refine op I J d = some R) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Contains decode R (a.value t * b.value t) := by
  induction d generalizing R with
  | zero =>
    exact s.mul _ _ _ _ _ hr (HardwareAffine.hull_sound s.mn s.mx ht (ha.value t))
      (HardwareAffine.hull_sound s.mn s.mx ht (hb.value t))
  | succ d ih =>
    simp only [refine, Bind.bind, Pure.pure] at hr
    split at hr <;> try contradiction
    rename_i Q hQ
    split at hr
    · rename_i O ho
      cases Option.some.inj hr
      obtain ⟨l,u,hl,hu,h⟩ := ih hQ
      obtain ⟨r,v,hr,hv,g⟩ := cover_sound s ha hb ho t ht
      exact ⟨_,_,s.mx _ _ _ _ hl hr,s.mn _ _ _ _ hu hv,max_le h.1 g.1,le_min h.2 g.2⟩
    · cases Option.some.inj hr
      exact ih hQ

/-- A successful baseline survives any failed refinement. Even with
rounding, each accepted intersection is a subset of the preceding result. -/
theorem nested (s : Sound decode op) (ha : Covers decode I a) (hb : Covers decode J b)
    (hp : refine op I J d = some P) :
    ∃ R, refine op I J (d+1) = some R ∧ ∀ x, Contains decode R x → Contains decode P x := by
  simp only [refine, Bind.bind, Pure.pure, hp]
  cases h : cover op d I J with
  | none => exact ⟨P,rfl,fun _ h => h⟩
  | some Q =>
    refine ⟨_,rfl,?_⟩
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨l,u,hl,hu,_⟩ := refine_sound s ha hb hp 0 h0
    obtain ⟨r,v,hr,hv,_⟩ := cover_sound s ha hb h 0 h0
    rintro x ⟨a,b,ea,eb,hx⟩
    cases Option.some.inj ((s.mx _ _ _ _ hl hr).symm.trans ea)
    cases Option.some.inj ((s.mn _ _ _ _ hu hv).symm.trans eb)
    exact ⟨_,_,hl,hu,(le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩

end GeneralizedIntervalArithmetic.DirectedRefinement
