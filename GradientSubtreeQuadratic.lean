import GradientSubtreeBounds

namespace GeneralizedIntervalArithmetic.GradientSubtree
open GradientRational GradientClip GradientInterior
open GradientBoundary (Pattern signed gate first second planes)
open GradientLine (Coord)
open GradientOptimal (scale Lookup)
open GradientZonotope (Vec)
open GradientWitness (Factor)
open GradientWidth (Inside)
open IntervalDotProduct (dot)

variable {n h k : ℕ} {I : GradientBox.Box Int n} {m : Model n h k}
  {x : Vec n} {ps : List (Point n)} {s : Pattern h k}
  {X D : QInterval} {a b : ℝ} {f g : Shared n}

private def edge (X : QInterval) (r d : ℚ) :=
  GradientProduct.range ⟨X.lo,X.hi⟩ ⟨r*X.lo+d,r*X.hi+d⟩

private theorem edge_mem (ha : X.Contains a) (r d : ℚ) :
    (edge X r d).Contains (a * (r*a+d)) := by
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, (1-t)*X.lo+t*X.hi = a := by
    rcases (ha.1.trans ha.2).eq_or_lt with h | h
    · exact ⟨0,by norm_num,by simpa using le_antisymm ha.1 (ha.2.trans_eq h.symm)⟩
    have hp := sub_pos.mpr h
    refine ⟨(a-X.lo)/(X.hi-X.lo),⟨div_nonneg (sub_nonneg.mpr ha.1) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right ha.2 _)⟩,?_⟩
    field_simp
    ring
  have h := GradientProduct.encloses ⟨X.lo,X.hi⟩ ⟨r*X.lo+d,r*X.hi+d⟩ t ht
  simp only [GradientProduct.value,QAffine.value,Rat.cast_add,Rat.cast_mul,he] at h
  convert h using 1
  rw [← he]
  ring

/-- For fixed a the product is affine in the intercept, even if a
changes sign. Each edge includes its possible stationary point. -/
def strip (X D : QInterval) (r : ℚ) :=
  let lo := edge X r D.lo
  if D.lo = D.hi then lo else lo.hull (edge X r D.hi)

theorem strip_sound (r : ℚ) (ha : X.Contains a) (hd : D.Contains (b - r*a)) :
    (strip X D r).Contains (a*b) := by
  have hl := edge_mem ha r D.lo
  have hu := edge_mem ha r D.hi
  have h₁ : r*a + (D.lo : ℝ) ≤ b := by linarith [hd.1]
  have h₂ : b ≤ r*a + (D.hi : ℝ) := by linarith [hd.2]
  simp only [strip]
  split
  · rename_i he
    rw [he] at h₁ hl
    rwa [he,le_antisymm h₂ h₁]
  have L := hull_encloses (J := edge X r D.hi) (.inl hl)
  have U := hull_encloses (I := edge X r D.lo) (.inr hu)
  rcases le_total 0 a with h|h
  · exact ⟨L.1.trans (mul_le_mul_of_nonneg_left h₁ h),
      (mul_le_mul_of_nonneg_left h₂ h).trans U.2⟩
  exact ⟨U.1.trans (mul_le_mul_of_nonpos_left h₂ h),
    (mul_le_mul_of_nonpos_left h₁ h).trans L.2⟩

/-- Tight on the relaxed strip itself. Its extreme points for the
product need not belong to the original clipped activation region. -/
theorem strip_exact (X D : QInterval) (r : ℚ) :
    GradientWidth.Exact {p : ℝ × ℝ | X.Contains p.1 ∧ D.Contains (p.2 - r*p.1)}
      (fun p => p.1*p.2) (strip X D r) := by
  let attained := fun v : ℚ => ∃ p : ℝ × ℝ,
    (X.Contains p.1 ∧ D.Contains (p.2 - r*p.1)) ∧ p.1*p.2 = v
  have ends (d : ℚ) (hd : D.Contains d) :
      attained (edge X r d).lo ∧ attained (edge X r d).hi := by
    let A : QAffine := ⟨X.lo,X.hi⟩
    let B : QAffine := ⟨r*X.lo+d,r*X.hi+d⟩
    have reach (v : ℚ) (hv : ∃ t ∈ Set.Icc (0:ℝ) 1, GradientProduct.value A B t = v) :
        attained v := by
      obtain ⟨t,ht,he⟩ := hv
      refine ⟨(A.value t,B.value t),⟨?_,?_⟩,he⟩
      · have h : (X.lo : ℝ) ≤ X.hi := Rat.cast_le.mpr X.ordered
        simp only [A,QAffine.value,QInterval.Contains]
        constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h),
          mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
      convert hd using 1
      simp only [A,B,QAffine.value,Rat.cast_add,Rat.cast_mul]
      ring
    have exactEdge := GradientProduct.exact_range A B
    exact ⟨reach _ exactEdge.lower,reach _ exactEdge.upper⟩
  suffices h : attained (strip X D r).lo ∧ attained (strip X D r).hi from
    ⟨fun _ p => strip_sound r p.1 p.2,h.1,h.2⟩
  have hD : (D.lo : ℝ) ≤ D.hi := Rat.cast_le.mpr D.ordered
  obtain ⟨lm,lM⟩ := ends D.lo ⟨le_rfl,hD⟩
  obtain ⟨um,uM⟩ := ends D.hi ⟨hD,le_rfl⟩
  change attained (strip X D r).lo ∧ attained (strip X D r).hi
  simp only [strip]
  split
  · exact ⟨lm,lM⟩
  simp only [QInterval.hull]
  constructor
  · rcases min_choice (edge X r D.lo).lo (edge X r D.hi).lo with e | e <;> rw [e] <;> assumption
  rcases max_choice (edge X r D.lo).hi (edge X r D.hi).hi with e | e <;> rw [e] <;> assumption

private def imagePairs (ps : List (Point n)) (f g : Shared n) :=
  ps.map fun p => (GradientClip.eval f.part p, GradientClip.eval g.part p)

private theorem firstSpan (ps : List (Point n)) (f g : Shared n) :
    spanOf Prod.fst (imagePairs ps f g) = extent f.part ps := by
  cases ps <;> simp [imagePairs,extent,spanOf,List.foldl_map,Function.comp_def]

private def project (r : ℚ) (p : ℚ × ℚ) := p.2 - r*p.1

private theorem projection (hx : Supported ps x) (f g : Shared n) (r : ℚ) :
    (spanOf (project r) (imagePairs ps f g)).Contains (val g.part x - r*val f.part x) := by
  let w : Vec n := fun i => slope g.part i - r*slope f.part i
  have eq (y : Vec n) : val g.part y - r*val f.part y =
      dot w y + (g.part.base - (r:ℝ)*f.part.base) := by
    simp only [val,LinearModelInference.predict,dot,w,sub_mul,mul_assoc,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have mem (p) (hp : p ∈ ps) := spanOf_mem (project r)
    (show (GradientClip.eval f.part p, GradientClip.eval g.part p) ∈ imagePairs ps f g from
       List.mem_map.mpr ⟨p,hp,rfl⟩)
  simp only [project,Rat.cast_sub,Rat.cast_mul,eval_eq,eq] at mem
  obtain ⟨p,hp,hl⟩ := hx (-w)
  obtain ⟨q,hq,hu⟩ := hx w
  simp only [dot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] at hl
  rw [eq]
  exact ⟨(mem p hp).1.trans (add_le_add_right hl _),
    (add_le_add_right hu _).trans (mem q hq).2⟩

/-- A secant across the widest span in the first factor. A poor
slope costs precision only. All points contribute to the intercept. -/
private def secant : List (ℚ × ℚ) → ℚ
  | [] => 0
  | p::ps =>
    let (l,h) := ps.foldl (fun (l,h) q =>
      (if q.1 < l.1 then q else l, if h.1 < q.1 then q else h)) (p,p)
    if l.1 = h.1 then 0 else (h.2-l.2)/(h.1-l.1)

def productBound (ps : List (Point n)) (f g : Shared n) :=
  let pairs := imagePairs ps f g
  let r := secant pairs
  let D := (spanOf (project r) pairs).add (g.rest.sub ((QInterval.point r).mul f.rest))
  strip ((spanOf Prod.fst pairs).add f.rest) D r

theorem productBound_sound (hx : Supported ps x) (ha : f.Tracks x a) (hb : g.Tracks x b) :
    (productBound ps f g).Contains (a*b) := by
  let r := secant (imagePairs ps f g)
  have hr : (QInterval.point r).Contains r := ⟨le_rfl,le_rfl⟩
  simp only [productBound,firstSpan]
  apply strip_sound r (ha.encloses hx)
  convert add_encloses (projection hx f g r) (sub_encloses hb (mul_encloses hr ha)) using 1
  ring

private def tighten (old new : QInterval) := (old.intersect new).getD old

private theorem tighten_inside (old new : QInterval) : Inside (tighten old new) old := by
  unfold tighten QInterval.intersect
  split
  · exact ⟨le_max_left _ _,min_le_left _ _⟩
  exact ⟨le_rfl,le_rfl⟩

private theorem tighten_mem (h : X.Contains a) (g : D.Contains a) :
    (tighten X D).Contains a := by
  unfold tighten
  cases he : X.intersect D with
  | none => exact h
  | some _ => exact (intersect_contains_iff he _).mpr ⟨h,g⟩

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

/-- Pull the gated coefficients outside the product so the residual
and the input or activation are evaluated at the same point. -/
@[inline]
private def products (m : Model n h k) (ps : List (Point n))
    (z : Vector QInterval h) (u : Vector QInterval k) (b : Vector (Shared n) k) (e : Shared n) :
    Lookup (Coord n h k) QInterval :=
  let a := firstForms m z
  let d := Vector.ofFn fun l : Fin k => masked u[l] (fixed (m.v l))
  let g := Vector.ofFn fun j : Fin h =>
    masked z[j] (weighted (fun l => m.U l j) 0 fun l => d[l])
  let inputs := Vector.ofFn fun i : Fin n => Thunk.mk fun _ =>
    productBound ps (pureForm (axis i)) e
  let hidden := Vector.ofFn fun j : Fin h => Thunk.mk fun _ => productBound ps a[j] e
  ⟨fun
    | .weight₁ j i => g[j].mul inputs[i].get
    | .weight₂ l j => d[l].mul hidden[j].get
    | .output l => productBound ps b[l] e
    | .bias₁ j => g[j].mul ((fixed scale).mul (e.bounds ps))
    | .bias₂ l => d[l].mul ((fixed (scale^2)).mul (e.bounds ps))
    | .bias => (e.bounds ps).mul (fixed (scale^3))⟩

private def isWeight : Coord n h k → Bool
  | .weight₁ .. | .weight₂ .. | .output .. => true
  | _ => false

/-- The affine interval is available immediately. The shared quadratic
work is suspended until a coordinate actually needs it. -/
structure Trial where
  old : QInterval
  eligible : Bool
  refined : Thunk QInterval

def Trial.choose (t : Trial) (skip : Bool) : QInterval :=
  if t.eligible && !skip then t.refined.get else t.old

@[inline]
def trials (m : Model n h k) (ps : List (Point n)) : Lookup (Coord n h k) Trial :=
  let z := Vector.ofFn fun j => extent (first m j) ps
  let a := Vector.ofFn fun j : Fin h => z[j].maximum (fixed 0)
  let out := sharedData m ps z
  let err := out.2.2.bounds ps
  let prior := assemble m ps true z a (out.1,err)
  let extra := Thunk.mk fun _ => products m ps z out.1 out.2.1 out.2.2
  ⟨fun q =>
    let old := prior.get q
    ⟨old,isWeight q && old.lo != old.hi && err.lo != err.hi,
      Thunk.mk fun _ => tighten old (extra.get.get q)⟩⟩

/-- Share the forward pass with the affine screen. Skip products on
dead coordinates, biases, and intervals already covered by witnesses. -/
@[inline]
def quadraticEnvelope (m : Model n h k) (ps : List (Point n))
    (skip : Coord n h k → QInterval → Bool := fun _ _ => false) :
    Lookup (Coord n h k) QInterval :=
  let ts := trials m ps
  ⟨fun q => let t := ts.get q; t.choose (skip q t.old)⟩

theorem quadratic_inside (m : Model n h k) (ps : List (Point n))
    (q : Coord n h k) (skip : Coord n h k → QInterval → Bool) :
    Inside ((quadraticEnvelope m ps skip).get q) ((envelope m ps true).get q) := by
  simp only [quadraticEnvelope,Trial.choose]
  split
  · exact tighten_inside _ _
  exact ⟨le_rfl,le_rfl⟩

/-- Even an arbitrary cost policy can only give up tightening, never
widen beyond the affine screen or cut into the full quadratic result. -/
theorem trial_sandwich (m : Model n h k) (ps : List (Point n)) (q : Coord n h k)
    (skip : Bool) :
    let t := (trials m ps).get q
    Inside ((quadraticEnvelope m ps).get q) (t.choose skip) ∧
    Inside (t.choose skip) ((envelope m ps true).get q) := by
  refine ⟨?_,quadratic_inside m ps q (fun _ _ => skip)⟩
  cases skip
  · exact ⟨le_rfl,le_rfl⟩
  simp only [Trial.choose,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false]
  exact quadratic_inside m ps q _

set_option maxHeartbeats 600000 in
private theorem products_sound (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    (q : Coord n h k) (hw : isWeight q = true) :
    let z := Vector.ofFn fun j => extent (first m j) ps
    let out := sharedData m ps z
    ((products m ps z out.1 out.2.1 out.2.2).get q).Contains (objective m s x q) := by
  obtain ⟨_,h₁,h₂⟩ := GradientBoundary.in_region.mp hs
  let z := Vector.ofFn fun j => extent (first m j) ps
  let out := sharedData m ps z
  let u := out.1
  let e := linear m.v (m.offset*scale^3) fun l => (gate (s.2 l) (second m s l)).2
  let c := fun l => if s.2 l then constant (n := n) (m.v l) else constant 0
  let δ := fun l => if s.2 l then times (m.v l) e else constant 0
  let d := Vector.ofFn fun l : Fin k => masked u[l] (fixed (m.v l))
  have hz (j : Fin h) : z[j].Contains (val (first m j) x) := by
    simp only [z,get]
    exact extent_sound hx _
  obtain ⟨hu,ha,hb,he⟩ := sharedData_sound hx h₁ h₂ hz
  have hd (l : Fin k) : d[l].Contains (val (c l) x) := by
    simp only [d,get,c]
    apply mask_mem (hu l) (h₂ l)
    rw [const_val]
    exact fixed_mem _
  have eq (l : Fin k) : val (δ l) x = val (c l) x * val e x := by
    cases hl : s.2 l <;> simp [δ,c,hl,times_val,const_val]
  match q with
  | .weight₁ j i =>
    let w := fun l => m.U l j
    let C := if s.1 j then linear w 0 c else constant 0
    let G := if s.1 j then linear w 0 δ else constant 0
    have hg : (masked z[j] (weighted w 0 fun l => d[l])).Contains (val C x) :=
      mask_mem (hz j) (h₁ j) (weighted_mem w 0 hd)
    have eg : val G x = val C x * val e x := by
      simp only [G,C]
      split
      · simp only [linear_val,Int.cast_zero,add_zero,Finset.sum_mul,eq,mul_assoc]
      simp [const_val]
    have h := mul_encloses hg (productBound_sound hx (pure_tracks (axis i)) he)
    rw [mul_comm (val (axis i) x),← mul_assoc,← eg] at h
    simpa only [products,get,objective,GradientBoundary.forms,blocks,blockTable,gate,δ,G,e,w,d,u,out,z] using h
  | .weight₂ l j =>
    have h := mul_encloses (hd l) (productBound_sound hx (ha j) he)
    rw [mul_comm (val (gate (s.1 j) (first m j)).2 x),← mul_assoc,← eq] at h
    simpa only [products,get,objective,GradientBoundary.forms,blocks,blockTable,gate,δ,e,d,u,out,z] using h
  | .output l =>
    have h := productBound_sound hx (hb l) he
    rw [mul_comm] at h
    exact h
  | .bias₁ _ | .bias₂ _ | .bias => contradiction

theorem trial_sound (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    (q : Coord n h k) (skip : Bool) :
    (((trials m ps).get q).choose skip).Contains (objective m s x q) := by
  have h := envelope_sound hx hs q true
  unfold Trial.choose
  split
  · rename_i guard
    simp only [trials,Bool.and_eq_true] at guard
    have hw : isWeight q = true := guard.1.1.1
    exact tighten_mem h (products_sound hx hs q hw)
  exact h

theorem quadratic_sound (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    (q : Coord n h k) (skip : Coord n h k → QInterval → Bool) :
    ((quadraticEnvelope m ps skip).get q).Contains (objective m s x q) :=
  trial_sound hx hs q _

end GeneralizedIntervalArithmetic.GradientSubtree
