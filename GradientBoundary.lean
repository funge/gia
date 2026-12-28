import GradientClip
import GradientComplete

namespace GeneralizedIntervalArithmetic.GradientBoundary
open HardwareAddition GradientRational GradientClip GradientBox GradientInterior
open GradientLine (Coord)
open GradientOptimal (scale scale_pos Tightest decode model Represents coordinates)
open GradientZonotope (Vec)
open GradientWitness (Factor)
open ReluTwoHidden (firstPreactivation secondPreactivation)
open Binary64 (Word)

variable {n h k : ℕ} {I : Box Int n} {m : Model n h k}
  {p : ReluTwoHidden.Params n h k} {t : ℝ} {D : Set (Vec n)} {y : Vec n}

/-- Only inputs at which both layers have strict signs. This does not
decide differentiability in the presence of a zero preactivation. -/
def regular (p : ReluTwoHidden.Params n h k) (D : Set (Vec n)) : Set (Vec n) :=
  {y | y ∈ D ∧ (∀ j, firstPreactivation p y j ≠ 0) ∧ (∀ l, secondPreactivation p y l ≠ 0)}

abbrev Pattern (h k : ℕ) := (Fin h → Bool) × (Fin k → Bool)

def signed (s : Bool) (a : Factor n) := if s then a else times (-1) a
def gate (s : Bool) (a : Factor n) := (s, if s then a else constant 0)

def first (m : Model n h k) (j : Fin h) : Factor n :=
  ⟨m.b j*scale,Vector.ofFn (m.W j)⟩

def second (m : Model n h k) (s : Pattern h k) (l : Fin k) : Factor n :=
  linear (m.U l) (m.d l*scale^2) fun j => (gate (s.1 j) (first m j)).2

def planes (m : Model n h k) (s : Pattern h k) :=
  (List.finRange h).map (fun j => signed (s.1 j) (first m j)) ++
  (List.finRange k).map (fun l => signed (s.2 l) (second m s l))

def forms (m : Model n h k) (s : Pattern h k) :=
  blocks m (fun j => gate (s.1 j) (first m j)) (fun l => gate (s.2 l) (second m s l))

private theorem sign_spec {s : Bool} {a : Factor n} {x : Vec n} {r S : ℝ}
    (hp : 0 < S) (he : val a x = r*S) :
    0 < val (signed s a) x ↔ r ≠ 0 ∧
      ((gate s a).1 = true ↔ 0 < r) ∧ (val (gate s a).2 x = ReluNetworkInference.relu r*S) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · cases s <;> simp [signed,gate,he,times_val,const_val,ReluNetworkInference.relu,
      hr.ne,hr.le,not_lt.mpr hr.le,mul_neg_of_neg_of_pos hr hp,
      not_lt.mpr (mul_neg_of_neg_of_pos hr hp).le]
  · cases s <;> simp [signed,gate,he,times_val]
  cases s <;> simp [signed,gate,he,times_val,const_val,ReluNetworkInference.relu,
    hr,hr.ne',hr.le,not_le.mpr hr,mul_pos hr hp,not_lt.mpr (mul_pos hr hp).le]

theorem in_region {x : Vec n} {s : Pattern h k} :
    x ∈ region I (planes m s) ↔ x ∈ Set.Icc (low I) (high I) ∧
      (∀ j, 0 < val (signed (s.1 j) (first m j)) x) ∧
      (∀ l, 0 < val (signed (s.2 l) (second m s l)) x) := by
  simp [region,planes,List.mem_append,or_imp,forall_and]

theorem pattern_cover (hi : InputBox D I) (hm : Represents scale m p t)
    (hy : y ∈ regular p D) : ∃ s, scaled y ∈ region I (planes m s) := by
  let s : Pattern h k := (fun j => decide (0 < firstPreactivation p y j),
    fun l => decide (0 < secondPreactivation p y l))
  have pos {r S : ℝ} (hr : r ≠ 0) (hs : 0 < S) {a : Factor n} (he : val a (scaled y) = r*S) :
      0 < val (signed (decide (0 < r)) a) (scaled y) := by
    rcases lt_or_gt_of_ne hr with h | h
    · simp [signed,not_lt.mpr h.le,times_val,he,mul_neg_of_neg_of_pos h hs]
    simp [signed,h,he,mul_pos h hs]
  have h1 (j) := pos (hy.2.1 j) (pow_pos scale_pos 2)
    (a := first m j) (first_val hm (fun _ => rfl) j)
  have a (j) := ((sign_spec (pow_pos scale_pos 2) (a := first m j)
    (first_val hm (fun _ => rfl) j)).mp (h1 j)).2.2
  exact ⟨s,in_region.mpr ⟨hi.mem hy.1,h1,fun l => pos (hy.2.2 l)
    (pow_pos scale_pos 3) (a := second m s l) (second_val hm a l)⟩⟩

theorem pattern_sound (hm : Represents scale m p t) (hy : y ∈ D) {s : Pattern h k}
    (hs : scaled y ∈ region I (planes m s)) :
    y ∈ regular p D ∧ ∀ q, val (forms m s q).1 (scaled y) * val (forms m s q).2 (scaled y) =
      q.get (ReluTwoHidden.gradient p y t) * (scale:ℝ)^7 := by
  obtain ⟨_,hs,ht⟩ := in_region.mp hs
  have a (j) := (sign_spec (pow_pos scale_pos 2)
    (first_val hm (fun _ => rfl) j)).mp (hs j)
  have b (l) := (sign_spec (pow_pos scale_pos 3)
    (second_val hm (fun j => (a j).2.2) l)).mp (ht l)
  exact ⟨⟨hy,fun j => (a j).1,fun l => (b l).1⟩,
    blocks_sound hm (fun _ => rfl) (fun j => (a j).2) (fun l => (b l).2)⟩

/-- Build the geometry once for all coordinates. -/
structure Cell (n h k : ℕ) where
  vertices : List (Point n)
  factors : Coord n h k → Factor n × Factor n

def cells (m : Model n h k) (I : Box Int n) : List (Cell n h k) :=
  ((GradientEdge.sides h).product (GradientEdge.sides k)).map fun s =>
    ⟨points I (planes m s),forms m s⟩

def ratio (z : ℚ) : Ratio := ⟨z.num,z.den⟩

def candidates (cs : List (Cell n h k)) (q : Coord n h k) : List Ratio :=
  cs.flatMap fun c =>
    let f := c.factors q
    (extrema c.vertices f.1 f.2).map ratio

private theorem mem_candidates {q : Coord n h k} {z : Ratio} :
    z ∈ candidates (cells m I) q ↔
    ∃ s, ∃ v ∈ extrema (points I (planes m s)) (forms m s q).1 (forms m s q).2,
      ratio v = z := by
  simp [candidates,cells,List.mem_product,GradientEdge.all_sides]

theorem ratio_val (v : ℚ) : (ratio v).value = v := by
  simp only [ratio,Ratio.value,Int.cast_natCast,Rat.cast_def]

theorem close_bounds {xs : List Ratio} {V : Set ℝ}
    (hb : ∀ v ∈ V, ∃ a ∈ xs, ∃ b ∈ xs, a.value ≤ v*(scale:ℝ)^7 ∧ v*(scale:ℝ)^7 ≤ b.value) :
    ∀ v ∈ closure V, ∃ a ∈ xs, ∃ b ∈ xs, a.value ≤ v*(scale:ℝ)^7 ∧ v*(scale:ℝ)^7 ≤ b.value := by
  let F := fun a b : Ratio => {v : ℝ | a.value ≤ v*(scale:ℝ)^7 ∧ v*(scale:ℝ)^7 ≤ b.value}
  have closed : IsClosed (⋃ a ∈ {a | a ∈ xs}, ⋃ b ∈ {b | b ∈ xs}, F a b) := by
    apply (List.finite_toSet xs).isClosed_biUnion
    intro a _
    apply (List.finite_toSet xs).isClosed_biUnion
    intro b _
    exact isClosed_Icc.preimage (show Continuous (fun v : ℝ => v*(scale:ℝ)^7) by fun_prop)
  have sub : V ⊆ ⋃ a ∈ {a | a ∈ xs}, ⋃ b ∈ {b | b ∈ xs}, F a b := by
    intro v hv
    simpa only [Set.mem_iUnion,Set.mem_setOf_eq,exists_prop,F] using hb v hv
  intro v hv
  simpa only [Set.mem_iUnion,Set.mem_setOf_eq,exists_prop,F] using closure_minimal sub closed hv

/-- The clipping history need only describe the same strict region.
A segment extremum is then a true limiting gradient value. -/
theorem candidate_limit (hi : InputBox D I) (hm : Represents scale m p t)
    (q : Coord n h k) (s : Pattern h k) {fs : List (Factor n)}
    (same : region I fs = region I (planes m s)) {v : ℚ}
    (hv : v ∈ extrema (points I fs) (forms m s q).1 (forms m s q).2) :
    0 < (ratio v).den ∧ ∃ y ∈ closure (rangeOf (regular p D) p t q),
      (ratio v).value = y*(scale:ℝ)^7 := by
  have hv' := extrema_limit hi.le hv
  rw [same] at hv'
  let g := fun x => val (forms m s q).1 x * val (forms m s q).2 x
  let f := fun r : ℝ => r/(scale:ℝ)^7
  have hc : Continuous f := by unfold f; fun_prop
  have sub : f '' (g '' region I (planes m s)) ⊆ rangeOf (regular p D) p t q := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hy := hx.1
    rw [← hi.image] at hy
    obtain ⟨y,hy,rfl⟩ := hy
    obtain ⟨hr,he⟩ := pattern_sound hm hy hx
    refine ⟨y,hr,?_⟩
    unfold f g
    rw [he,mul_div_cancel_right₀ _ (pow_pos scale_pos 7).ne']
  refine ⟨by simpa [ratio] using v.den_pos, f v,
    closure_mono sub (mem_closure_image hc.continuousAt hv'),?_⟩
  rw [ratio_val]
  exact (div_mul_cancel₀ _ (pow_pos scale_pos 7).ne').symm

/-- A candidate can be a one-sided limit. Closing the set of strict
gradient values retains exactly the same closed interval enclosures. -/
theorem exact_candidates_of (hi : InputBox D I) (hm : Represents scale m p t)
    (q : Coord n h k) {xs : List Ratio} (cuts : Pattern h k → List (Factor n))
    (same : ∀ s, region I (cuts s) = region I (planes m s))
    (mem : ∀ {z}, z ∈ xs ↔ ∃ s, ∃ v ∈ extrema (points I (cuts s))
      (forms m s q).1 (forms m s q).2, ratio v = z) :
    ExactList xs (closure (rangeOf (regular p D) p t q)) := by
  constructor
  · intro z hz
    obtain ⟨s,v,hv,rfl⟩ := mem.mp hz
    exact candidate_limit hi hm q s (same s) hv
  apply close_bounds
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨s,hs⟩ := pattern_cover hi hm hy
  have hs' := hs
  rw [← same s] at hs'
  obtain ⟨l,hl,u,hu,he⟩ := extrema_cover hs' (forms m s q).1 (forms m s q).2
  refine ⟨ratio l,mem.mpr ⟨s,l,hl,rfl⟩,ratio u,mem.mpr ⟨s,u,hu,rfl⟩,?_⟩
  rw [ratio_val,ratio_val,← (pattern_sound hm hy.1 hs).2 q]
  exact he

theorem exact_candidates (hi : InputBox D I) (hm : Represents scale m p t) (q : Coord n h k) :
    ExactList (candidates (cells m I) q) (closure (rangeOf (regular p D) p t q)) :=
  exact_candidates_of hi hm q (planes m) (fun _ => rfl) mem_candidates

/-- Round the complete candidate family in the shared coordinate order. -/
def finish (source : Coord n h k → List Ratio) : Option (List (Bounds Word)) :=
  (coordinates n h k).mapM fun q => rounded id id (source q)

/-- Exact reference evaluator on validated scaled inputs. Empty regular
domains and finite-range overflow both return none. -/
def evaluate (m : Model n h k) (I : Box Int n) : Option (List (Bounds Word)) :=
  let cs := cells m I
  finish (candidates cs)

private theorem fits_closed {V : Set ℝ} : Fits (closure V) ↔ Fits V := by
  constructor
  · rintro ⟨i,j,l,u,hi,hj,h⟩
    exact ⟨i,j,l,u,hi,hj,subset_closure.trans h⟩
  rintro ⟨i,j,l,u,hi,hj,h⟩
  exact ⟨i,j,l,u,hi,hj,closure_minimal h isClosed_Icc⟩

private theorem tight {V : Set ℝ} {B : Bounds Word} (h : Tightest B (closure V)) :
    Tightest B V := by
  obtain ⟨l,u,hl,hu,hc,hm⟩ := h
  exact ⟨l,u,hl,hu,subset_closure.trans hc,fun i j a b hi hj hv =>
    hm i j a b hi hj (closure_minimal hv isClosed_Icc)⟩

variable {source : Coord n h k → List Ratio}

theorem finish_iff
    (spec : ∀ q, ExactList (source q) (closure (rangeOf (regular p D) p t q))) :
    (∃ R, finish source = some R) ↔ (regular p D).Nonempty ∧ AllFit (regular p D) p t := by
  simp only [finish,map_spec]
  constructor
  · intro h
    constructor
    · obtain ⟨B,hB⟩ := h .bias (GradientOptimal.mem_coordinates _)
      have he := spec .bias
      cases hx : source .bias with
      | nil => simp [hx,rounded] at hB
      | cons z zs =>
        rw [hx] at he
        obtain ⟨_,v,hv,_⟩ := he.attained z List.mem_cons_self
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty] at hn
        simp [rangeOf,hn] at hv
    intro q
    obtain ⟨B,hB⟩ := h q (GradientOptimal.mem_coordinates _)
    exact fits_closed.mp (fits_of_success (spec q) hB)
  rintro ⟨hne,hf⟩ q _
  obtain ⟨B,hB,_⟩ := rounded_complete ((hne.image _).mono subset_closure)
    (spec q) (fits_closed.mpr (hf q))
  exact ⟨B,hB⟩

theorem finish_optimal
    (spec : ∀ q, ExactList (source q) (closure (rangeOf (regular p D) p t q)))
    {R : List (Bounds Word)} (hr : finish source = some R) :
    (∀ y ∈ regular p D, HasFDerivAt (ReluTwoHidden.loss y t)
      (ReluTwoHidden.pairing (ReluTwoHidden.gradient p y t)) p) ∧
      OptimalTable (regular p D) p t R := by
  obtain ⟨hne,hf⟩ := (finish_iff spec).mp ⟨R,hr⟩
  refine ⟨fun y hy => ReluTwoHidden.hasFDerivAt_loss _ _ _ hy.2.1 hy.2.2,?_⟩
  unfold finish at hr
  apply List.Forall₂.imp _ (map_pairs hr)
  intro q B hb
  obtain ⟨P,hp,h⟩ := rounded_complete ((hne.image _).mono subset_closure)
    (spec q) (fits_closed.mpr (hf q))
  cases Option.some.inj (hb.symm.trans hp)
  exact tight h

theorem evaluate_iff (hi : InputBox D I) (hm : Represents scale m p t) :
    (∃ R, evaluate m I = some R) ↔ (regular p D).Nonempty ∧ AllFit (regular p D) p t :=
  finish_iff (exact_candidates hi hm)

theorem evaluate_optimal (hi : InputBox D I) (hm : Represents scale m p t)
    {R : List (Bounds Word)} (hr : evaluate m I = some R) :
    (∀ y ∈ regular p D, HasFDerivAt (ReluTwoHidden.loss y t)
      (ReluTwoHidden.pairing (ReluTwoHidden.gradient p y t)) p) ∧
      OptimalTable (regular p D) p t R :=
  finish_optimal (exact_candidates hi hm) hr

/-- No stability assumption on the input box. Every coefficient gets
its least finite binary64 enclosure over all strict inputs together. -/
theorem binary64_crossing {F : Type} {bits : F → Word} {X : Box F n}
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

end GeneralizedIntervalArithmetic.GradientBoundary
