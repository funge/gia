import GradientPruning

namespace GeneralizedIntervalArithmetic.GradientSubtree
open HardwareAddition GradientRational GradientClip GradientBox GradientInterior
open GradientBoundary (Pattern signed gate first second planes forms regular ratio finish)
open GradientLine (Coord)
open GradientOptimal (scale model Represents decode Lookup)
open GradientSubdivision (constraints cuts)
open GradientZonotope (Vec)
open GradientWitness (Factor)
open Binary64 (Word)

variable {n h k r : ℕ} {I : Box Int n} {m : Model n h k}
  {θ : ReluTwoHidden.Params n h k} {t : ℝ} {D : Set (Vec n)}
  {x : Vec n} {ps : List (Point n)} {s : Pattern h k}

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

def spanOf {α : Type} (f : α → ℚ) : List α → QInterval
  | [] => .point 0
  | p::ps => ps.foldl (fun b q => b.hull (.point (f q))) (.point (f p))

theorem spanOf_mem {α : Type} {ps : List α} (f : α → ℚ) {p : α} (hp : p ∈ ps) :
    (spanOf f ps).Contains (f p) := by
  cases ps with
  | nil => contradiction
  | cons q qs =>
    have aux (rs : List α) (b : QInterval)
        (h : b.Contains (f p) ∨ p ∈ rs) :
        (rs.foldl (fun c z => c.hull (.point (f z))) b).Contains (f p) := by
      induction rs generalizing b with
      | nil => simpa using h
      | cons z zs ih =>
        apply ih
        rcases h with ha | ha
        · exact .inl (hull_encloses (.inl ha))
        rcases List.mem_cons.mp ha with rfl | hb
        · exact .inl (hull_encloses (.inr ⟨le_rfl,le_rfl⟩))
        exact .inr hb
    apply aux
    rcases List.mem_cons.mp hp with rfl | h
    · exact .inl ⟨le_rfl,le_rfl⟩
    exact .inr h

/-- Bound a linear objective on the current clipped geometry. The empty
case is unreachable for a supported input. -/
def extent (a : Factor n) (ps : List (Point n)) := spanOf (GradientClip.eval a) ps

private theorem extent_mem (a : Factor n) {p : Point n} (hp : p ∈ ps) :
    (extent a ps).Contains (val a (real p)) := by
  rw [← eval_eq]
  exact spanOf_mem _ hp

theorem extent_sound (hx : Supported ps x) (a : Factor n) :
    (extent a ps).Contains (val a x) := by
  obtain ⟨p,hp,hl⟩ := hx (-slope a)
  obtain ⟨q,hq,hu⟩ := hx (slope a)
  simp only [IntervalDotProduct.dot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,
    neg_le_neg_iff] at hl
  exact ⟨(extent_mem a hp).1.trans (add_le_add_right hl _),
    (add_le_add_right hu _).trans (extent_mem a hq).2⟩

def fixed (c : Int) := QInterval.point c

theorem fixed_mem (c : Int) : (fixed c).Contains c := by
  simp [fixed,QInterval.Contains,QInterval.point]

def weighted (w : Fin r → Int) (c : Int) (a : Fin r → QInterval) : QInterval :=
  let v := Vector.ofFn fun i => (fixed (w i)).mul (a i)
  ⟨(∑ i : Fin r, v[i].lo) + c, (∑ i : Fin r, v[i].hi) + c,
    add_le_add_right (Finset.sum_le_sum fun i _ => v[i].ordered) _⟩

theorem weighted_mem (w : Fin r → Int) (c : Int)
    {a : Fin r → QInterval} {f : Fin r → Factor n} (ha : ∀ i, (a i).Contains (val (f i) x)) :
    (weighted w c a).Contains (val (linear w c f) x) := by
  have h (i) := mul_encloses (fixed_mem (w i)) (ha i)
  simp only [weighted,QInterval.Contains,Rat.cast_add,Rat.cast_sum,Rat.cast_intCast,
    linear_val,get]
  exact ⟨add_le_add_right (Finset.sum_le_sum fun i _ => (h i).1) _,
    add_le_add_right (Finset.sum_le_sum fun i _ => (h i).2) _⟩

/-- The strict domain excludes equality. A zero endpoint permits only
the sign on the other side. A crossing retains both possibilities. -/
def masked (z d : QInterval) :=
  if z.hi ≤ 0 then fixed 0 else if 0 ≤ z.lo then d else (fixed 0).hull d

private theorem gate_mem {b : Bool} {a : Factor n} {z : QInterval}
    (hz : z.Contains (val a x)) (hs : 0 < val (signed b a) x) :
    (z.maximum (fixed 0)).Contains (val (gate b a).2 x) := by
  have h := maximum_encloses hz (fixed_mem 0)
  cases b <;> simp [signed,times_val] at hs <;>
    simpa [gate,const_val,hs.le] using h

theorem mask_mem {b : Bool} {a f : Factor n} {z d : QInterval}
    (hz : z.Contains (val a x)) (hs : 0 < val (signed b a) x)
    (hd : d.Contains (val f x)) :
    (masked z d).Contains (val (if b then f else constant 0) x) := by
  cases b <;> simp [signed,times_val] at hs
  · have h : ¬ 0 ≤ z.lo := fun e => (not_le.mpr hs) ((Rat.cast_nonneg.mpr e).trans hz.1)
    simp only [masked,if_neg h,Bool.false_eq_true,if_false,const_val]
    split
    · exact fixed_mem 0
    exact hull_encloses (.inl (fixed_mem 0))
  have h : ¬ z.hi ≤ 0 := fun e => (not_le.mpr hs) (hz.2.trans (Rat.cast_nonpos.mpr e))
  simp only [masked,if_neg h,if_true]
  split
  · exact hd
  exact hull_encloses (.inr hd)

/-- An affine function of the original input and a rational interval
for the terms whose activation is still unresolved. -/
structure Shared (n : ℕ) where
  part : Factor n
  rest : QInterval

def Shared.Tracks (f : Shared n) (x : Vec n) (v : ℝ) :=
  f.rest.Contains (v - val f.part x)

def Shared.bounds (f : Shared n) (ps : List (Point n)) :=
  (extent f.part ps).add f.rest

theorem Shared.Tracks.encloses {f : Shared n} {v : ℝ} (h : f.Tracks x v) (hx : Supported ps x) :
    (f.bounds ps).Contains v := by
  have hv := add_encloses (extent_sound hx f.part) h
  rw [add_sub_cancel] at hv
  exact hv

def pureForm (a : Factor n) : Shared n := ⟨a,fixed 0⟩

/-- Preserve every one-sided affine contribution, including its
remainder. Only a crossing needs a fresh independent interval. -/
def rectify (z : QInterval) (f : Shared n) : Shared n :=
  if z.hi ≤ 0 then pureForm (constant 0)
  else if 0 ≤ z.lo then f
  else ⟨constant 0,z.maximum (fixed 0)⟩

theorem pure_tracks (a : Factor n) : (pureForm a).Tracks x (val a x) := by
  simp [Shared.Tracks,pureForm,fixed,QInterval.Contains,QInterval.point]

theorem rectify_tracks {a : Factor n} {b : Bool} {f : Shared n} {z : QInterval}
    (hz : z.Contains (val a x)) (hs : 0 < val (signed b a) x)
    (hf : f.Tracks x (val a x)) :
    (rectify z f).Tracks x (val (gate b a).2 x) := by
  unfold rectify
  split
  · rename_i hi
    cases b
    · exact pure_tracks _
    simp [signed] at hs
    exact ((not_le.mpr hs) (hz.2.trans (Rat.cast_nonpos.mpr hi))).elim
  split
  · rename_i lo
    cases b
    · simp [signed,times_val] at hs
      exact ((not_le.mpr hs) ((Rat.cast_nonneg.mpr lo).trans hz.1)).elim
    exact hf
  simpa only [Shared.Tracks,const_val,Int.cast_zero,sub_zero] using gate_mem hz hs

def combine (w : Fin r → Int) (c : Int) (f : Fin r → Shared n) : Shared n :=
  ⟨linear w c fun i => (f i).part, weighted w 0 fun i => (f i).rest⟩

theorem combine_tracks (w : Fin r → Int) (c : Int)
    {f : Fin r → Shared n} {a : Fin r → Factor n}
    (h : ∀ i, (f i).Tracks x (val (a i) x)) :
    (combine w c f).Tracks x (val (linear w c a) x) := by
  have hm (i) := mul_encloses (fixed_mem (w i)) (h i)
  simp only [Shared.Tracks,combine,weighted,QInterval.Contains,get,linear_val,
    add_sub_add_right_eq_sub,← Finset.sum_sub_distrib,← mul_sub,
    Rat.cast_add,Rat.cast_sum,Rat.cast_intCast,Int.cast_zero,add_zero]
  exact ⟨Finset.sum_le_sum fun i _ => (hm i).1, Finset.sum_le_sum fun i _ => (hm i).2⟩

def firstForms (m : Model n h k) (z : Vector QInterval h) :=
  Vector.ofFn fun j : Fin h => rectify z[j] (pureForm (first m j))

def secondForms (m : Model n h k) (z : Vector QInterval h) :=
  let a := firstForms m z
  Vector.ofFn fun l => combine (m.U l) (m.d l*scale^2) fun j => a[j]

/-- Combine first, then range the resulting affine part over the
clipped points. The readout uses the same rule a second time. -/
def sharedData (m : Model n h k) (ps : List (Point n)) (z : Vector QInterval h) :=
  let f := secondForms m z
  let u := Vector.ofFn fun l : Fin k => f[l].bounds ps
  let b := Vector.ofFn fun l : Fin k => rectify u[l] f[l]
  let e := combine m.v (m.offset*scale^3) fun l => b[l]
  (u,b,e)

def sharedForward (m : Model n h k) (ps : List (Point n)) (z : Vector QInterval h) :=
  let out := sharedData m ps z
  (out.1,out.2.2.bounds ps)

theorem sharedData_sound {z : Vector QInterval h} (hx : Supported ps x)
    (h₁ : ∀ j, 0 < val (signed (s.1 j) (first m j)) x)
    (h₂ : ∀ l, 0 < val (signed (s.2 l) (second m s l)) x)
    (hz : ∀ j : Fin h, z[j].Contains (val (first m j) x)) :
    let out := sharedData m ps z
    (∀ l : Fin k, out.1[l].Contains (val (second m s l) x)) ∧
    (∀ j : Fin h, (firstForms m z)[j].Tracks x (val (gate (s.1 j) (first m j)).2 x)) ∧
    (∀ l : Fin k, out.2.1[l].Tracks x (val (gate (s.2 l) (second m s l)).2 x)) ∧
    out.2.2.Tracks x (val (linear m.v (m.offset*scale^3)
      fun l => (gate (s.2 l) (second m s l)).2) x) := by
  have ha (j : Fin h) : (firstForms m z)[j].Tracks x (val (gate (s.1 j) (first m j)).2 x) := by
    simp only [firstForms,get]
    exact rectify_tracks (hz j) (h₁ j) (pure_tracks _)
  let f := secondForms m z
  have hf (l : Fin k) : f[l].Tracks x (val (second m s l) x) := by
    simp only [f,secondForms,get]
    exact combine_tracks _ _ ha
  have hu (l : Fin k) := (hf l).encloses hx
  have hb (l : Fin k) := rectify_tracks (hu l) (h₂ l) (hf l)
  simp only [sharedData,get]
  exact ⟨hu,ha,hb,combine_tracks _ _ hb⟩

theorem sharedForward_sound {z : Vector QInterval h} (hx : Supported ps x)
    (h₁ : ∀ j, 0 < val (signed (s.1 j) (first m j)) x)
    (h₂ : ∀ l, 0 < val (signed (s.2 l) (second m s l)) x)
    (hz : ∀ j : Fin h, z[j].Contains (val (first m j) x)) :
    let out := sharedForward m ps z
    (∀ l : Fin k, out.1[l].Contains (val (second m s l) x)) ∧
    out.2.Contains (val (linear m.v (m.offset*scale^3)
      fun l => (gate (s.2 l) (second m s l)).2) x) := by
  obtain ⟨hu,_,_,he⟩ := sharedData_sound hx h₁ h₂ hz
  exact ⟨hu,he.encloses hx⟩

private theorem extent_witness (a : Factor n) (hne : ps ≠ []) :
    (∃ p ∈ ps, GradientClip.eval a p = (extent a ps).lo) ∧
    (∃ p ∈ ps, GradientClip.eval a p = (extent a ps).hi) := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    let occurs := fun v => ∃ q ∈ p::ps, GradientClip.eval a q = v
    have aux (xs : List (Point n)) (sub : xs ⊆ p::ps) (b : QInterval)
        (hl : occurs b.lo) (hu : occurs b.hi) :
        let out := xs.foldl (fun t q => t.hull (.point (GradientClip.eval a q))) b
        occurs out.lo ∧ occurs out.hi := by
      induction xs generalizing b with
      | nil => exact ⟨hl,hu⟩
      | cons q qs ih =>
        have hq : occurs (GradientClip.eval a q) := ⟨q,sub List.mem_cons_self,rfl⟩
        apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        · change occurs (min b.lo (GradientClip.eval a q))
          rcases min_choice b.lo (GradientClip.eval a q) with e | e <;> rw [e] <;> assumption
        change occurs (max b.hi (GradientClip.eval a q))
        rcases max_choice b.hi (GradientClip.eval a q) with e | e <;> rw [e] <;> assumption
    have hp : occurs (GradientClip.eval a p) := ⟨p,List.mem_cons_self,rfl⟩
    exact aux ps (List.subset_cons_of_subset _ (List.Subset.refl _)) (.point _) hp hp

variable {fs : List (Factor n)}

/-- Clipped points give both extrema of an affine objective. A listed
point on a boundary is approachable from this same strict region. -/
theorem extent_exact (hi : low I ≤ high I) (hn : (region I fs).Nonempty) (a : Factor n) :
    GradientWidth.Exact (closure (region I fs)) (val a) (extent a (points I fs)) := by
  obtain ⟨y,hy⟩ := hn
  obtain ⟨_,hp,_⟩ := support hy 0
  obtain ⟨⟨p,hp,el⟩,⟨q,hq,eu⟩⟩ := extent_witness a (List.ne_nil_of_mem hp)
  refine ⟨?_,⟨real p,approachable ⟨y,hy⟩ (points_valid hi hp).1,?_⟩,
    ⟨real q,approachable ⟨y,hy⟩ (points_valid hi hq).1,?_⟩⟩
  · have hc : Continuous (val a) := by
      unfold val LinearModelInference.predict IntervalDotProduct.dot
      fun_prop
    exact fun _ hx => closure_minimal (fun _ h => extent_sound (support h) a)
      (isClosed_Icc.preimage hc) hx
  · rw [← eval_eq,el]
  rw [← eval_eq,eu]

private theorem fixed_form {a : Factor n} {b : Bool} (hi : low I ≤ high I)
    (hn : (region I fs).Nonempty) (hs : signed b a ∈ fs) :
    rectify (extent a (points I fs)) (pureForm a) = pureForm (gate b a).2 := by
  obtain ⟨y,hy⟩ := hn
  have sign := hy.2 _ hs
  have bound := extent_sound (support hy) a
  obtain ⟨_,hp,_⟩ := support hy 0
  obtain ⟨⟨p,hp,el⟩,⟨q,hq,eu⟩⟩ := extent_witness a (List.ne_nil_of_mem hp)
  have lo := (points_valid hi hp).1.2 _ hs
  have top := (points_valid hi hq).1.2 _ hs
  cases b
  · simp [signed,times_val] at top
    rw [← eval_eq,eu,Rat.cast_nonpos] at top
    simp [rectify,top,gate]
  simp [signed] at lo sign
  rw [← eval_eq,el,Rat.cast_nonneg] at lo
  have pos := Rat.cast_pos.mp (sign.trans_le bound.2)
  simp [rectify,not_le.mpr pos,lo,gate]

private theorem pure_combine (w : Fin r → Int) (c : Int) (f : Fin r → Factor n) :
    combine w c (fun i => pureForm (f i)) = pureForm (linear w c f) := by
  have hz : weighted w 0 (fun _ => fixed 0) = fixed 0 := by
    simp [weighted,fixed,QInterval.point,QInterval.mul,get]
  exact congrArg (Shared.mk (linear w c f)) hz

/-- Once the first mask is fixed, even an unresolved second neuron
has its least closed interval on this clipped region. -/
theorem second_exact (hi : low I ≤ high I) (hn : (region I fs).Nonempty)
    (hs : ∀ j, signed (s.1 j) (first m j) ∈ fs) (l : Fin k) :
    let ps := points I fs
    let z := Vector.ofFn fun j => extent (first m j) ps
    GradientWidth.Exact (closure (region I fs)) (val (second m s l)) (sharedForward m ps z).1[l] := by
  let z := Vector.ofFn fun j => extent (first m j) (points I fs)
  let A := fun j => (gate (s.1 j) (first m j)).2
  have ha (j : Fin h) : (firstForms m z)[j] = pureForm (A j) := by
    simp only [firstForms,z,get]
    exact fixed_form hi hn (hs j)
  have hf : (secondForms m z)[l] = pureForm (second m s l) := by
    simp only [secondForms,get,ha]
    exact pure_combine _ _ A
  have eq (a : Factor n) : (pureForm a).bounds (points I fs) = extent a (points I fs) := by
    simp [pureForm,Shared.bounds,QInterval.add,fixed,QInterval.point]
  change GradientWidth.Exact _ _ (sharedForward m (points I fs) z).1[l]
  simp only [sharedForward,sharedData,get,hf,eq]
  exact extent_exact hi hn _

/-- The same residual multiplies every second-layer delta. Sum the
gated coefficients first so cancellation survives backpropagation. -/
def sharedDelta (m : Model n h k) (u : Vector QInterval k) (err : QInterval) (j : Fin h) :=
  (weighted (fun l => m.U l j) 0 (fun l => masked u[l] (fixed (m.v l)))).mul err

theorem sharedDelta_sound {u : Vector QInterval k} {err : QInterval} {e : Factor n}
    (hu : ∀ l : Fin k, u[l].Contains (val (second m s l) x))
    (h₂ : ∀ l, 0 < val (signed (s.2 l) (second m s l)) x)
    (he : err.Contains (val e x)) (j : Fin h) :
    (sharedDelta m u err j).Contains (val (linear (fun l => m.U l j) 0
      fun l => if s.2 l then times (m.v l) e else constant 0) x) := by
  have coeff (l : Fin k) : (masked u[l] (fixed (m.v l))).Contains
      (val (if s.2 l then constant (m.v l) else constant 0) x) := by
    apply mask_mem (hu l) (h₂ l)
    rw [const_val]
    exact fixed_mem _
  convert mul_encloses (weighted_mem (fun l => m.U l j) 0 coeff) he using 1
  simp only [linear_val,Int.cast_zero,add_zero,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  cases s.2 l <;> simp [const_val,times_val,mul_assoc]

private def forwardRanges (shared : Bool) (m : Model n h k) (ps : List (Point n))
    (z a : Vector QInterval h) :=
  if shared then sharedForward m ps z
  else
    let u := Vector.ofFn fun l => weighted (m.U l) (m.d l*scale^2) fun j => a[j]
    (u,weighted m.v (m.offset*scale^3) fun l => u[l].maximum (fixed 0))

@[inline]
def assemble (m : Model n h k) (ps : List (Point n)) (shared : Bool)
    (z a : Vector QInterval h) (out : Vector QInterval k × QInterval) :
    Lookup (Coord n h k) QInterval :=
  let u := out.1
  let e := out.2
  let d := Vector.ofFn fun l : Fin k => masked u[l] ((fixed (m.v l)).mul e)
  let g := Vector.ofFn fun j : Fin h => masked z[j] (if shared then sharedDelta m u e j
    else weighted (fun l => m.U l j) 0 fun l => d[l])
  let inputs := Vector.ofFn fun i : Fin n => extent (axis i) ps
  ⟨fun
    | .weight₁ j i => g[j].mul inputs[i]
    | .bias₁ j => g[j].mul (fixed scale)
    | .weight₂ l j => d[l].mul a[j]
    | .bias₂ l => d[l].mul (fixed (scale^2))
    | .output l => e.mul (u[l].maximum (fixed 0))
    | .bias => e.mul (fixed (scale^3))⟩

/-- A single rational forward/backward pass over a partial region.
The resulting box is used only to reject subtrees. -/
@[inline]
def envelope (m : Model n h k) (ps : List (Point n)) (shared : Bool := false) :
    Lookup (Coord n h k) QInterval :=
  let z := Vector.ofFn fun j => extent (first m j) ps
  let a := Vector.ofFn fun j : Fin h => z[j].maximum (fixed 0)
  let out := forwardRanges shared m ps z a
  assemble m ps shared z a out

noncomputable def objective (m : Model n h k) (s : Pattern h k) (x : Vec n) (q : Coord n h k) :=
  val (forms m s q).1 x * val (forms m s q).2 x

set_option maxHeartbeats 450000 in
theorem envelope_sound (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    (q : Coord n h k) (shared : Bool := false) :
    ((envelope m ps shared).get q).Contains (objective m s x q) := by
  obtain ⟨_,h₁,h₂⟩ := GradientBoundary.in_region.mp hs
  let z := Vector.ofFn fun j => extent (first m j) ps
  let a := Vector.ofFn fun j : Fin h => z[j].maximum (fixed 0)
  let out := forwardRanges shared m ps z a
  let u := out.1
  let err := out.2
  let d := Vector.ofFn fun l : Fin k => masked u[l] ((fixed (m.v l)).mul err)
  let g := Vector.ofFn fun j : Fin h => masked z[j] (if shared then sharedDelta m u err j
    else weighted (fun l => m.U l j) 0 fun l => d[l])
  let inputs := Vector.ofFn fun i : Fin n => extent (axis i) ps
  let A := fun j => gate (s.1 j) (first m j)
  let B := fun l => gate (s.2 l) (second m s l)
  let e := linear m.v (m.offset*scale^3) fun l => (B l).2
  let δ := Vector.ofFn fun l => if (B l).1 then times (m.v l) e else constant 0
  let γ := Vector.ofFn fun j => if (A j).1 then
    linear (fun l => m.U l j) 0 (fun l => δ[l]) else constant 0
  have hz (j : Fin h) : z[j].Contains (val (first m j) x) := by
    rw [show z[j] = _ from get _ j]
    exact extent_sound hx _
  have ha (j : Fin h) : a[j].Contains (val (A j).2 x) := by
    simp only [a,get]
    exact gate_mem (hz j) (h₁ j)
  have hforward : (∀ l : Fin k, u[l].Contains (val (second m s l) x)) ∧
      err.Contains (val e x) := by
    cases shared
    · have hu (l) := weighted_mem (m.U l) (m.d l*scale^2) ha
      simp only [u,err,out,forwardRanges,Bool.false_eq_true,if_false,get]
      exact ⟨hu,weighted_mem _ _ (fun l => gate_mem (hu l) (h₂ l))⟩
    exact sharedForward_sound hx h₁ h₂ hz
  obtain ⟨hu,he⟩ := hforward
  have hb (l : Fin k) : (u[l].maximum (fixed 0)).Contains (val (B l).2 x) :=
    gate_mem (hu l) (h₂ l)
  have hd (l : Fin k) : d[l].Contains (val δ[l] x) := by
    simp only [d,δ,get]
    apply mask_mem (hu l) (h₂ l)
    rw [times_val]
    exact mul_encloses (fixed_mem _) he
  have hg (j : Fin h) : g[j].Contains (val γ[j] x) := by
    simp only [g,γ,get]
    apply mask_mem (hz j) (h₁ j)
    split
    · simp only [δ,get]
      exact sharedDelta_sound hu h₂ he j
    exact weighted_mem _ _ hd
  have hc (c : Int) : (fixed c).Contains (val (constant (n := n) c) x) := by
    rw [const_val]
    exact fixed_mem c
  match q with
  | .weight₁ j i =>
    have hi : inputs[i].Contains (val (axis i) x) := by
      simp only [inputs,get]
      exact extent_sound hx _
    exact mul_encloses (hg j) hi
  | .bias₁ j => exact mul_encloses (hg j) (hc scale)
  | .weight₂ l j => exact mul_encloses (hd l) (ha j)
  | .bias₂ l => exact mul_encloses (hd l) (hc (scale^2))
  | .output l => exact mul_encloses he (hb l)
  | .bias => exact mul_encloses he (hc (scale^3))

end GeneralizedIntervalArithmetic.GradientSubtree
