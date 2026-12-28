import GradientBoundary

namespace GeneralizedIntervalArithmetic.GradientSubdivision
open HardwareAddition GradientRational GradientClip GradientBox GradientInterior
open GradientBoundary (Pattern signed first second forms planes regular Cell candidates finish)
open GradientLine (Coord)
open GradientOptimal (scale model Represents decode)
open GradientZonotope (Vec)
open GradientWitness (Factor)
open Binary64 (Word)

variable {n h k r : ℕ} {I : Box Int n} {m : Model n h k}
  {p : ReluTwoHidden.Params n h k} {t : ℝ} {D : Set (Vec n)}

abbrev Branch (n r : ℕ) := (Fin r → Bool) × List (Point n)

/-- Extend each surviving partial pattern by one neuron. Processing
indices in descending order agrees with the right fold in points.
An empty prefix never reaches another neuron. -/
def layer : {r : ℕ} → (Fin r → Factor n) → List (Point n) → List (Branch n r)
  | 0, _, ps => if ps.isEmpty then [] else [(fun _ => false, ps)]
  | r+1, a, ps =>
    (layer (r := r) (fun i => a i.succ) ps).flatMap fun b =>
      [false,true].filterMap fun s =>
        let qs := advance (signed s (a 0)) b.2
        if qs.isEmpty then none else some (Fin.cons s b.1,qs)

def constraints (a : Fin r → Factor n) (s : Fin r → Bool) : List (Factor n) :=
  (List.finRange r).map fun i => signed (s i) (a i)

private theorem nil_advance (a : Factor n) : advance a [] = [] := by simp [advance]

/-- At every depth the frontier contains precisely those sign patterns
whose clipped list is nonempty, with the geometry computed just once. -/
theorem layer_spec (a : Fin r → Factor n) (fs : List (Factor n)) (s : Fin r → Bool)
    (qs : List (Point n)) :
    (s,qs) ∈ layer a (points I fs) ↔
      qs = points I (constraints a s ++ fs) ∧ qs ≠ [] := by
  induction r generalizing qs with
  | zero =>
    have he : s = fun _ => false := funext fun i => Fin.elim0 i
    subst s
    simp only [layer,constraints,List.finRange_zero,List.map_nil,List.nil_append,
      List.isEmpty_iff]
    split <;> simp_all
  | succ r ih =>
    let rest : Fin r → Factor n := fun i => a i.succ
    let tail := points I (constraints rest (Fin.tail s) ++ fs)
    have eq : points I (constraints a s ++ fs) = advance (signed (s 0) (a 0)) tail := by
      simp only [constraints,List.finRange_succ,List.map_cons,List.map_map,List.cons_append,
        points,tail,rest,Function.comp_def,Fin.tail]
    rw [eq,layer,List.mem_flatMap]
    constructor
    · rintro ⟨⟨v,ps⟩,hv,h⟩
      obtain ⟨b,_,hb⟩ := List.mem_filterMap.mp h
      dsimp only at hb
      split at hb <;> try contradiction
      rename_i positive
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      obtain ⟨rfl,_⟩ := (ih rest v ps).mp hv
      exact ⟨rfl,mt List.isEmpty_iff.mpr positive⟩
    · rintro ⟨rfl,h⟩
      have ne : tail ≠ [] := by intro e; rw [e,nil_advance] at h; contradiction
      refine ⟨(Fin.tail s,tail),(ih rest _ _).mpr ⟨rfl,ne⟩,List.mem_filterMap.mpr
        ⟨s 0,by cases s 0 <;> simp,?_⟩⟩
      simp only [List.isEmpty_iff,if_neg h,Fin.cons_self_tail]

/-- A retained mask has an actual strict input in the parent box.
This includes masks with some zero-valued vertices. -/
theorem layer_feasible (hi : low I ≤ high I) (a : Fin r → Factor n)
    (fs : List (Factor n)) (s : Fin r → Bool) :
    (∃ qs, (s,qs) ∈ layer a (points I fs)) ↔
      (region I (constraints a s ++ fs)).Nonempty := by
  constructor
  · rintro ⟨qs,hq⟩
    obtain ⟨rfl,ne⟩ := (layer_spec a fs s qs).mp hq
    obtain ⟨_,hp⟩ := List.exists_mem_of_ne_nil _ ne
    exact (points_valid hi hp).2
  rintro ⟨x,hx⟩
  obtain ⟨_,hp,_⟩ := support hx 0
  exact ⟨_,(layer_spec a fs s _).mpr ⟨rfl,List.ne_nil_of_mem hp⟩⟩

/-- Second-layer cuts depend on the completed first mask only. -/
def next (m : Model n h k) (s : Fin h → Bool) : Fin k → Factor n :=
  second m (s,fun _ => false)

def cuts (m : Model n h k) (s : Pattern h k) : List (Factor n) :=
  constraints (next m s.1) s.2 ++ constraints (first m) s.1

theorem same_region (s : Pattern h k) :
    region I (cuts m s) = region I (planes m s) := by
  ext x
  simp only [region,cuts,planes,constraints,next,second,Set.mem_setOf_eq,List.mem_append]
  simp only [or_comm]

def leaves (m : Model n h k) (I : Box Int n) : List (Pattern h k × List (Point n)) :=
  (layer (first m) (points I [])).flatMap fun b =>
    (layer (next m b.1) b.2).map fun c => ((b.1,c.1),c.2)

theorem leaves_spec (hi : low I ≤ high I) (s : Pattern h k) (qs : List (Point n)) :
    (s,qs) ∈ leaves m I ↔
      qs = points I (cuts m s) ∧ (region I (planes m s)).Nonempty := by
  have base (u : Fin h → Bool) (vs : List (Point n)) :
      (u,vs) ∈ layer (first m) (points I []) ↔
        vs = points I (constraints (first m) u) ∧ vs ≠ [] := by
    simpa using layer_spec (I := I) (first m) [] u vs
  rw [← same_region]
  unfold leaves
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨u,vs⟩,hu,h⟩
    obtain ⟨⟨v,ws⟩,hv,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl,_⟩ := (base u vs).mp hu
    exact ⟨((layer_spec _ _ v ws).mp hv).1,(layer_feasible hi _ _ v).mp ⟨_,hv⟩⟩
  rintro ⟨rfl,x,hx⟩
  have h₁ : x ∈ region I (constraints (first m) s.1) :=
    ⟨hx.1,fun a ha => hx.2 _ (List.mem_append.mpr (.inr ha))⟩
  obtain ⟨_,hp,_⟩ := support h₁ 0
  obtain ⟨_,hq,_⟩ := support hx 0
  refine ⟨(s.1,_),(base s.1 _).mpr ⟨rfl,List.ne_nil_of_mem hp⟩,List.mem_map.mpr
    ⟨(s.2,_),(layer_spec (I := I) (next m s.1) _ _ _).mpr ⟨rfl,List.ne_nil_of_mem hq⟩,rfl⟩⟩

def cells (m : Model n h k) (I : Box Int n) : List (Cell n h k) :=
  (leaves m I).map fun b => ⟨b.2,forms m b.1⟩

private theorem mem_candidates (hi : low I ≤ high I) {q : Coord n h k} {z : Ratio} :
    z ∈ candidates (cells m I) q ↔
      ∃ s, ∃ v ∈ extrema (points I (cuts m s)) (forms m s q).1 (forms m s q).2,
        GradientBoundary.ratio v = z := by
  simp only [candidates,cells,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨⟨s,vs⟩,hs,rfl⟩,v,hv,he⟩
    obtain ⟨rfl,_⟩ := (leaves_spec hi s vs).mp hs
    exact ⟨s,v,hv,he⟩
  rintro ⟨s,v,hv,he⟩
  have h : (region I (planes m s)).Nonempty := by
    obtain ⟨_,hp,_⟩ := List.mem_flatMap.mp hv
    rw [← same_region]
    exact (points_valid hi hp).2
  exact ⟨_,⟨(s,_),(leaves_spec hi _ _).mpr ⟨rfl,h⟩,rfl⟩,v,hv,he⟩

/-- Stable boxes keep the low-rank sweep. Only an unresolved sign
requires constructing corners and activation regions. -/
inductive Plan (n h k : ℕ) where
  | stable (f : Coord n h k → Factor n × Factor n)
  | divided (cs : List (Cell n h k))

@[nospecialize]
def plan {M : Type → Type} [Monad M] (m : Model n h k) (I : Box Int n) : M (Plan n h k) := do
  let some f ← factors m I | return .divided (cells m I)
  return .stable f

def source (I : Box Int n) : Plan n h k → Coord n h k → List Ratio
  | .stable f => fun q => sweep I (f q).1 (f q).2
  | .divided cs => candidates cs

def evaluate (m : Model n h k) (I : Box Int n) : Option (List (Bounds Word)) :=
  finish (source I (plan (M := Id) m I))

theorem stable_result (hi : InputBox D I) (hm : Represents scale m p t) (hs : Stable p D) :
    evaluate m I = direct (M := Id) m I := by
  obtain ⟨f,hf⟩ := (factors_iff hi hm).mpr hs
  simp only [evaluate,plan,direct,Bind.bind,Pure.pure,hf,finish,source]

theorem exact_candidates (hi : InputBox D I) (hm : Represents scale m p t) (q : Coord n h k) :
    ExactList (source I (plan (M := Id) m I) q) (closure (rangeOf (regular p D) p t q)) := by
  simp only [plan,Bind.bind,Pure.pure]
  cases hf : factors (M := Id) m I with
  | none =>
    exact GradientBoundary.exact_candidates_of hi hm q (cuts m)
      (fun s => same_region s) (mem_candidates hi.le)
  | some f =>
    have hs := (factors_iff hi hm).mp ⟨f,hf⟩
    have eq : regular p D = D := Set.Subset.antisymm (fun _ h => h.1)
      (fun y hy => ⟨hy,hs y hy⟩)
    rw [eq]
    have h := exact_sweep hi hm hf q
    refine ⟨fun z hz => ?_,GradientBoundary.close_bounds h.bounds⟩
    obtain ⟨hd,v,hv,he⟩ := h.attained z hz
    exact ⟨hd,v,subset_closure hv,he⟩

theorem evaluate_iff (hi : InputBox D I) (hm : Represents scale m p t) :
    (∃ R, evaluate m I = some R) ↔ (regular p D).Nonempty ∧ AllFit (regular p D) p t :=
  GradientBoundary.finish_iff (exact_candidates hi hm)

theorem evaluate_optimal (hi : InputBox D I) (hm : Represents scale m p t)
    {R : List (Bounds Word)} (hr : evaluate m I = some R) :
    (∀ y ∈ regular p D, HasFDerivAt (ReluTwoHidden.loss y t)
      (ReluTwoHidden.pairing (ReluTwoHidden.gradient p y t)) p) ∧
      OptimalTable (regular p D) p t R :=
  GradientBoundary.finish_optimal (exact_candidates hi hm) hr

/-- Pruning prefixes preserves completeness and tightness across all
strict inputs, with no regularity assumption on the remaining inputs. -/
theorem binary64_subdivision {F : Type} {bits : F → Word} {X : Box F n}
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F}
    (hm : GradientAffine.Model (decode bits) p t W b U d v c T)
    (hne : (regular p (domain (decode bits) X)).Nonempty)
    (hf : AllFit (regular p (domain (decode bits) X)) p t) :
    ∃ R, evaluate (model bits W b U d v c T) (GradientOptimal.box bits X) = some R ∧
      (∀ y ∈ regular p (domain (decode bits) X), HasFDerivAt (ReluTwoHidden.loss y t)
        (ReluTwoHidden.pairing (ReluTwoHidden.gradient p y t)) p) ∧
      OptimalTable (regular p (domain (decode bits) X)) p t R := by
  have hi := input_box (X := X) (bits := bits) (hne.mono (fun _ h => h.1))
  have hr := GradientOptimal.model_rep hm
  obtain ⟨R,hR⟩ := (evaluate_iff hi hr).mpr ⟨hne,hf⟩
  exact ⟨R,hR,evaluate_optimal hi hr hR⟩

end GeneralizedIntervalArithmetic.GradientSubdivision
