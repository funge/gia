import GradientSubdivision

namespace GeneralizedIntervalArithmetic.GradientPruning
open GradientWidth (Inside)
open GradientProduct (range value exact_range)

/-- The two affine values at a vertex of one feasible region. -/
abbrev Pair := ℚ × ℚ
abbrev Region := List Pair

def product (p : Pair) := p.1 * p.2

def span (f : Pair → ℚ) (p : Pair) : Region → QInterval
  | [] => .point (f p)
  | q::qs => (QInterval.point (f q)).hull (span f p qs)

/-- The factor box is an outer bound only. It never supplies witnesses. -/
def outer (p : Pair) (ps : Region) :=
  (span Prod.fst p ps).mul (span Prod.snd p ps)

def segment (p q : Pair) := range ⟨p.1,q.1⟩ ⟨p.2,q.2⟩

def middle (p q : Pair) := (p.1*q.2 + q.1*p.2)/2

structure State where
  best : QInterval
  skipped : ℕ := 0
  tested : ℕ := 0
  solved : ℕ := 0

/-- The endpoints have already been witnessed. Test the middle
Bernstein coefficient before doing an exact stationary-point solve. -/
def edge (s : State) (p q : Pair) : State :=
  let m := middle p q
  if s.best.lo ≤ m ∧ m ≤ s.best.hi then {s with tested := s.tested+1}
  else ⟨s.best.hull (segment p q),s.skipped,s.tested+1,s.solved+1⟩

def row (p : Pair) (s : State) : Region → State
  | [] => s
  | q::qs => row p (edge s p q) qs

/-- Only unordered distinct pairs remain after seeding the vertices. -/
def pairs (s : State) : Region → State
  | [] => s
  | p::ps => pairs (row p s ps) ps

def visit (s : State) : Region → State
  | [] => s
  | p::ps =>
    let bound := outer p ps
    if s.best.lo ≤ bound.lo ∧ bound.hi ≤ s.best.hi then {s with skipped := s.skipped+1}
    else pairs s (p::ps)

def walk (s : State) : List Region → State
  | [] => s
  | ps::rest => walk (visit s ps) rest

def search (rs : List Region) : Option State :=
  match rs.flatten with
  | [] => none
  | p::ps => some (walk {best := span product p ps} rs)

variable {p q : Pair} {ps : Region} {rs : List Region} {s u : State} {I J : QInterval}

private theorem span_spec (f : Pair → ℚ) (p : Pair) (ps : Region) :
    let b := span f p ps
    (∀ x ∈ p::ps, b.lo ≤ f x ∧ f x ≤ b.hi) ∧
      (∃ x ∈ p::ps, f x = b.lo) ∧ ∃ x ∈ p::ps, f x = b.hi := by
  induction ps with
  | nil => simp [span,QInterval.point]
  | cons q qs ih =>
    obtain ⟨h,⟨l,hl,el⟩,⟨v,hv,ev⟩⟩ := ih
    have sub {x : Pair} (hx : x ∈ p::qs) : x ∈ p::q::qs := by simp at *; tauto
    simp only [span,QInterval.hull,QInterval.point]
    refine ⟨?_,?_,?_⟩
    · intro x hx
      by_cases e : x = q
      · subst x; exact ⟨min_le_left _ _,le_max_left _ _⟩
      obtain ⟨a,b⟩ := h x (by simp at hx ⊢; tauto)
      exact ⟨(min_le_right _ _).trans a,b.trans (le_max_right _ _)⟩
    · rcases le_total (f q) (span f p qs).lo with a | a
      · exact ⟨q,by simp,(min_eq_left a).symm⟩
      exact ⟨l,sub hl,el.trans (min_eq_right a).symm⟩
    rcases le_total (f q) (span f p qs).hi with a | a
    · exact ⟨v,sub hv,ev.trans (max_eq_right a).symm⟩
    exact ⟨q,by simp,(max_eq_left a).symm⟩

noncomputable def atTime (p q : Pair) :=
  value ⟨p.1,q.1⟩ ⟨p.2,q.2⟩

def Covers (I : QInterval) (p q : Pair) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, I.Contains (atTime p q t)

private theorem widen (h : Inside I J) {v : ℝ} (hv : I.Contains v) : J.Contains v :=
  ⟨(Rat.cast_le.mpr h.1).trans hv.1,hv.2.trans (Rat.cast_le.mpr h.2)⟩

private theorem blend (I : QInterval) {x y t : ℝ} (hx : I.Contains x) (hy : I.Contains y)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : I.Contains ((1-t)*x+t*y) := by
  have a := sub_nonneg.mpr ht.2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 a,mul_le_mul_of_nonneg_left hy.1 ht.1]
  nlinarith [mul_le_mul_of_nonneg_left hx.2 a,mul_le_mul_of_nonneg_left hy.2 ht.1]

/-- Independent affine ranges bound the whole region, including any
stationary point in the interior of a segment. -/
theorem outer_covers {x y : Pair} (hx : x ∈ p::ps) (hy : y ∈ p::ps) :
    Covers (outer p ps) x y := by
  have h (f : Pair → ℚ) (z) (hz : z ∈ p::ps) : (span f p ps).Contains (f z) :=
    ⟨Rat.cast_le.mpr ((span_spec f p ps).1 z hz).1,Rat.cast_le.mpr ((span_spec f p ps).1 z hz).2⟩
  intro t ht
  exact mul_encloses (blend _ (h Prod.fst _ hx) (h Prod.fst _ hy) ht)
    (blend _ (h Prod.snd _ hx) (h Prod.snd _ hy) ht)

/-- The quadratic is a convex combination of its two endpoint values
and one cross coefficient. That coefficient need not be attainable. -/
theorem middle_covers (hp : I.Contains (product p)) (hq : I.Contains (product q))
    (hm : I.lo ≤ middle p q ∧ middle p q ≤ I.hi) : Covers I p q := by
  have h : I.Contains (middle p q) := ⟨Rat.cast_le.mpr hm.1,Rat.cast_le.mpr hm.2⟩
  intro t ht
  convert blend I (blend I hp h ht) (blend I h hq ht) ht using 1
  simp only [atTime,value,QAffine.value,product,middle,Rat.cast_div,Rat.cast_mul,
    Rat.cast_add,Rat.cast_ofNat]
  ring

private theorem Covers.flip (h : Covers I p q) : Covers I q p := by
  intro t ht
  have a := h (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  convert a using 1
  simp only [atTime,value,QAffine.value]
  ring

private theorem Covers.ends (h : Covers I p q) : Inside (segment p q) I := by
  obtain ⟨_,⟨l,hl,el⟩,⟨u,hu,eu⟩⟩ := exact_range ⟨p.1,q.1⟩ ⟨p.2,q.2⟩
  exact ⟨Rat.cast_le.mp ((h l hl).1.trans_eq el), Rat.cast_le.mp (eu.symm.trans_le (h u hu).2)⟩

/-- A witness is one of the exact extrema used by the unpruned sweep.
A vertex is a witness on the constant segment from itself to itself. -/
def Witness (rs : List Region) (z : ℚ) : Prop :=
  ∃ ps ∈ rs, ∃ p ∈ ps, ∃ q ∈ ps, z = (segment p q).lo ∨ z = (segment p q).hi

private theorem same (p : Pair) (t : ℝ) : atTime p p t = product p := by
  simp only [atTime,value,QAffine.value,product,Rat.cast_mul]
  ring

private theorem vertex (h : p ∈ rs.flatten) : Witness rs (product p) := by
  obtain ⟨ps,hr,hp⟩ := List.mem_flatten.mp h
  obtain ⟨t,_,e⟩ := (exact_range ⟨p.1,p.1⟩ ⟨p.2,p.2⟩).lower
  exact ⟨ps,hr,p,hp,p,hp,.inl (Rat.cast_injective ((same p t).symm.trans e))⟩

structure Valid (rs : List Region) (s : State) : Prop where
  lower : Witness rs s.best.lo
  upper : Witness rs s.best.hi
  vertices : ∀ p ∈ rs.flatten, s.best.Contains (product p)

private structure Step (rs : List Region) (s u : State) : Prop where
  valid : Valid rs u
  grows : Inside s.best u.best

private theorem Step.refl (h : Valid rs s) : Step rs s s := ⟨h,le_rfl,le_rfl⟩

private theorem Step.trans {v : State} (h : Step rs s u) (g : Step rs u v) : Step rs s v :=
  ⟨g.valid,g.grows.1.trans h.grows.1,h.grows.2.trans g.grows.2⟩

private theorem Step.keep (h : Step rs s u) (hc : Covers s.best p q) : Covers u.best p q :=
  fun t ht => widen h.grows (hc t ht)

private theorem edge_spec (h : Valid rs s) (hr : ps ∈ rs) (hp : p ∈ ps) (hq : q ∈ ps) :
    Step rs s (edge s p q) ∧ Covers (edge s p q).best p q := by
  simp only [edge]
  split
  · rename_i hm
    exact ⟨⟨⟨h.lower,h.upper,h.vertices⟩,le_rfl,le_rfl⟩,
      middle_covers (h.vertices p (List.mem_flatten.mpr ⟨_,hr,hp⟩))
        (h.vertices q (List.mem_flatten.mpr ⟨_,hr,hq⟩)) hm⟩
  have l : Witness rs (segment p q).lo := ⟨ps,hr,p,hp,q,hq,.inl rfl⟩
  have u : Witness rs (segment p q).hi := ⟨ps,hr,p,hp,q,hq,.inr rfl⟩
  refine ⟨⟨⟨?_,?_,fun x hx => hull_encloses (.inl (h.vertices x hx))⟩,
    min_le_left _ _,le_max_left _ _⟩,fun t ht => hull_encloses
      (.inr (GradientProduct.encloses ⟨p.1,q.1⟩ ⟨p.2,q.2⟩ t ht))⟩
  · change Witness rs (min s.best.lo (segment p q).lo)
    exact (min_choice s.best.lo (segment p q).lo).elim
      (fun e => e.symm ▸ h.lower) (fun e => e.symm ▸ l)
  change Witness rs (max s.best.hi (segment p q).hi)
  exact (max_choice s.best.hi (segment p q).hi).elim
    (fun e => e.symm ▸ h.upper) (fun e => e.symm ▸ u)

private theorem row_spec (h : Valid rs s) (hr : ps ∈ rs) (hp : p ∈ ps)
    {qs : Region} (sub : qs ⊆ ps) :
    Step rs s (row p s qs) ∧ ∀ q ∈ qs, Covers (row p s qs).best p q := by
  induction qs generalizing s with
  | nil => exact ⟨.refl h,by simp⟩
  | cons q qs ih =>
    obtain ⟨hs,hc⟩ := edge_spec h hr hp (sub List.mem_cons_self)
    obtain ⟨hu,ht⟩ := ih hs.valid (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    exact ⟨hs.trans hu,List.forall_mem_cons.mpr ⟨hu.keep hc,ht⟩⟩

private theorem pairs_spec (h : Valid rs s) (hr : ps ∈ rs) {qs : Region} (sub : qs ⊆ ps) :
    Step rs s (pairs s qs) ∧ ∀ p ∈ qs, ∀ q ∈ qs, Covers (pairs s qs).best p q := by
  induction qs generalizing s with
  | nil => exact ⟨.refl h,by simp⟩
  | cons p qs ih =>
    have hp := sub (List.mem_cons_self (a := p))
    have tail : qs ⊆ ps := fun _ hx => sub (List.mem_cons_of_mem _ hx)
    obtain ⟨hs,hc⟩ := row_spec h hr hp tail
    obtain ⟨hu,ht⟩ := ih hs.valid tail
    refine ⟨hs.trans hu,?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · intro t _
      rw [same]
      exact hu.valid.vertices _ (List.mem_flatten.mpr ⟨_,hr,hp⟩)
    · exact hu.keep (hc _ hy')
    · exact (hu.keep (hc _ hx')).flip
    exact ht _ hx' _ hy'

private theorem visit_spec (h : Valid rs s) (hr : ps ∈ rs) :
    Step rs s (visit s ps) ∧ ∀ p ∈ ps, ∀ q ∈ ps, Covers (visit s ps).best p q := by
  cases ps with
  | nil => exact ⟨.refl h,by simp⟩
  | cons p ps =>
    simp only [visit]
    split
    · rename_i hb
      exact ⟨⟨⟨h.lower,h.upper,h.vertices⟩,le_rfl,le_rfl⟩,
        fun _ hx _ hy t ht => widen hb (outer_covers hx hy t ht)⟩
    exact pairs_spec h hr (fun _ h => h)

private theorem walk_spec (h : Valid rs s) {todo : List Region} (sub : todo ⊆ rs) :
    Step rs s (walk s todo) ∧
      ∀ ps ∈ todo, ∀ p ∈ ps, ∀ q ∈ ps, Covers (walk s todo).best p q := by
  induction todo generalizing s with
  | nil => exact ⟨.refl h,by simp⟩
  | cons ps rest ih =>
    obtain ⟨hs,hc⟩ := visit_spec h (sub List.mem_cons_self)
    obtain ⟨hu,ht⟩ := ih hs.valid (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    exact ⟨hs.trans hu,List.forall_mem_cons.mpr ⟨fun p hp q hq => hu.keep (hc p hp q hq),ht⟩⟩

/-- Both returned endpoints are witnessed and every omitted segment
extremum lies between them, even after successive incumbent updates. -/
theorem search_spec (hr : search rs = some s) :
    Valid rs s ∧ ∀ z, Witness rs z → s.best.lo ≤ z ∧ z ≤ s.best.hi := by
  unfold search at hr
  split at hr <;> try contradiction
  rename_i p ps he
  cases Option.some.inj hr
  have init : Valid rs {best := span product p ps} := by
    obtain ⟨hc,⟨l,hl,el⟩,⟨u,hu,eu⟩⟩ := span_spec product p ps
    refine ⟨el ▸ vertex (rs := rs) (he.symm ▸ hl),eu ▸ vertex (rs := rs) (he.symm ▸ hu),?_⟩
    intro x hx
    obtain ⟨a,b⟩ := hc x (he ▸ hx)
    exact ⟨Rat.cast_le.mpr a,Rat.cast_le.mpr b⟩
  obtain ⟨hs,hc⟩ := walk_spec init (todo := rs) (fun _ h => h)
  refine ⟨hs.valid,?_⟩
  rintro _ ⟨us,h,p,hp,q,hq,e⟩
  have hi := (hc us h p hp q hq).ends
  rcases e with rfl | rfl
  · exact ⟨hi.1,(segment p q).ordered.trans hi.2⟩
  exact ⟨hi.1.trans (segment p q).ordered,hi.2⟩

open HardwareAddition GradientRational GradientBox GradientInterior
open GradientBoundary (Cell candidates ratio regular finish)
open GradientLine (Coord)
open GradientOptimal (model Represents decode scale)
open GradientZonotope (Vec)
open GradientSubdivision (Plan plan)
open Binary64 (Word)

variable {n h k : ℕ} {I : Box Int n} {m : Model n h k}
  {θ : ReluTwoHidden.Params n h k} {t : ℝ} {D : Set (Vec n)}

/-- Evaluate each affine form just once per listed vertex. The pairs
are cached for both the cheap bound and any required exact solves. -/
def regions (cs : List (Cell n h k)) (q : Coord n h k) : List Region :=
  cs.map fun c =>
    let f := c.factors q
    c.vertices.map fun p => (GradientClip.eval f.1 p, GradientClip.eval f.2 p)

private theorem mem_candidates {cs : List (Cell n h k)} {q : Coord n h k} {z : Ratio} :
    z ∈ candidates cs q ↔ ∃ v, Witness (regions cs q) v ∧ ratio v = z := by
  simp only [candidates,GradientClip.extrema,List.mem_flatMap,List.mem_map,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨c,hc,v,⟨x,hx,y,hy,hv⟩,he⟩
    exact ⟨v,⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,_,List.mem_map.mpr ⟨x,hx,rfl⟩,
      _,List.mem_map.mpr ⟨y,hy,rfl⟩,hv⟩,he⟩
  rintro ⟨v,⟨ps,hr,p,hp,r,hq,hw⟩,he⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact ⟨c,hc,v,⟨x,hx,y,hy,hw⟩,he⟩

def endpoints : Option State → List Ratio
  | none => []
  | some s => [ratio s.best.lo,ratio s.best.hi]

private theorem ratio_le {a b : ℚ} (h : a ≤ b) : (ratio a).value ≤ (ratio b).value := by
  have eq (x : ℚ) : (ratio x).value = x := by
    simp only [ratio,Ratio.value,Int.cast_natCast,Rat.cast_def]
  rw [eq,eq]
  exact Rat.cast_le.mpr h

/-- The two witnesses retain the complete exact range of the unpruned
candidate family. This also handles an empty strict domain. -/
theorem pruned_exact {cs : List (Cell n h k)} {q : Coord n h k} {V : Set ℝ}
    (h : ExactList (candidates cs q) V) :
    ExactList (endpoints (search (regions cs q))) V := by
  cases hs : search (regions cs q) with
  | none =>
    have empty : (regions cs q).flatten = [] := by
      unfold search at hs
      split at hs <;> first | assumption | contradiction
    refine ⟨by simp [endpoints],?_⟩
    intro v hv
    obtain ⟨_,hz,_⟩ := h.bounds v hv
    obtain ⟨_,⟨ps,hr,p,hp,_⟩,_⟩ := mem_candidates.mp hz
    exact (List.ne_nil_of_mem (List.mem_flatten.mpr ⟨ps,hr,hp⟩) empty).elim
  | some s =>
    obtain ⟨ok,all⟩ := search_spec hs
    constructor
    · intro z hz
      apply h.attained
      apply mem_candidates.mpr
      simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at hz
      exact hz.elim (fun e => ⟨_,ok.lower,e.symm⟩) (fun e => ⟨_,ok.upper,e.symm⟩)
    intro v hv
    obtain ⟨l,hl,u,hu,le,ge⟩ := h.bounds v hv
    obtain ⟨a,ha,rfl⟩ := mem_candidates.mp hl
    obtain ⟨b,hb,rfl⟩ := mem_candidates.mp hu
    exact ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ List.mem_cons_self,
      (ratio_le (all a ha).1).trans le,ge.trans (ratio_le (all b hb).2)⟩

def source (I : Box Int n) : Plan n h k → Coord n h k → List Ratio
  | .stable f => GradientSubdivision.source I (.stable f)
  | .divided cs => fun q => endpoints (search (regions cs q))

def evaluate (m : Model n h k) (I : Box Int n) : Option (List (Bounds Word)) :=
  finish (source I (plan (M := Id) m I))

theorem exact_candidates (hi : InputBox D I) (hm : Represents scale m θ t) (q : Coord n h k) :
    ExactList (source I (plan (M := Id) m I) q) (closure (rangeOf (regular θ D) θ t q)) := by
  have h := GradientSubdivision.exact_candidates hi hm q
  cases he : plan (M := Id) m I <;> rw [he] at h
  · exact h
  exact pruned_exact h

theorem evaluate_iff (hi : InputBox D I) (hm : Represents scale m θ t) :
    (∃ R, evaluate m I = some R) ↔ (regular θ D).Nonempty ∧ AllFit (regular θ D) θ t :=
  GradientBoundary.finish_iff (exact_candidates hi hm)

theorem evaluate_optimal (hi : InputBox D I) (hm : Represents scale m θ t)
    {R : List (Bounds Word)} (hr : evaluate m I = some R) :
    (∀ y ∈ regular θ D, HasFDerivAt (ReluTwoHidden.loss y t)
      (ReluTwoHidden.pairing (ReluTwoHidden.gradient θ y t)) θ) ∧
      OptimalTable (regular θ D) θ t R :=
  GradientBoundary.finish_optimal (exact_candidates hi hm) hr

/-- Pruning feasible regions and individual segments preserves the
least finite binary64 enclosure across all strict inputs. -/
theorem binary64_pruning {F : Type} {bits : F → Word} {X : Box F n}
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F}
    (hm : GradientAffine.Model (decode bits) θ t W b U d v c T)
    (hne : (regular θ (domain (decode bits) X)).Nonempty)
    (hf : AllFit (regular θ (domain (decode bits) X)) θ t) :
    ∃ R, evaluate (model bits W b U d v c T) (GradientOptimal.box bits X) = some R ∧
      (∀ y ∈ regular θ (domain (decode bits) X), HasFDerivAt (ReluTwoHidden.loss y t)
        (ReluTwoHidden.pairing (ReluTwoHidden.gradient θ y t)) θ) ∧
      OptimalTable (regular θ (domain (decode bits) X)) θ t R := by
  have hi := input_box (X := X) (bits := bits) (hne.mono (fun _ h => h.1))
  have hr := GradientOptimal.model_rep hm
  obtain ⟨R,hR⟩ := (evaluate_iff hi hr).mpr ⟨hne,hf⟩
  exact ⟨R,hR,evaluate_optimal hi hr hR⟩

end GeneralizedIntervalArithmetic.GradientPruning
