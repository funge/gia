import GradientBoxProgram
import CertifiedGradient

namespace GeneralizedIntervalArithmetic.GradientBox
open HardwareAddition DirectedGradient DirectedTwoHiddenProgram GradientLine
open CertifiedGradient (Witness)
open AdaptiveGradient (region)
open ReluTwoHidden (Params loss pairing gradient)

variable {F Q : Type} {n h k : ℕ} {decode : F → Option ℝ} {e : Engine F Id}
  {X Y Z : Box F n} {i : Fin n} {v : F} {P L R : Table F Q}
  {f : (Fin n → ℝ) → Q → ℝ} {ok : (Fin n → ℝ) → Prop}

def domain (decode : F → Option ℝ) (X : Box F n) : Set (Fin n → ℝ) :=
  {x | ∀ i, Contains decode (X i) (x i)}

private theorem singleton {a : F} {x : ℝ} (h : decode a = some x) :
    Contains decode (point a) x := ⟨_,_,h,h,le_rfl,le_rfl⟩

private theorem cut_sound (s : Valid decode e) {B : Bounds F} {l u : ℝ}
    (hl : decode B.lo = some l) (hu : decode B.hi = some u) (hc : cut e B = some v) :
    ∃ c, decode v = some c ∧ l < c ∧ c < u := by
  simp only [cut, DirectedRefinement.midpoint,Bind.bind,Pure.pure] at hc
  split at hc <;> try contradiction
  rename_i M hM
  split at hM <;> try contradiction
  rename_i A hA
  split at hM <;> try contradiction
  rename_i D hD
  obtain ⟨x,y,hx,hy,_⟩ := s.ops.add _ _ _ _ _ hM
    (s.ops.mul _ _ _ _ _ hA s.ops.half (singleton hl))
    (s.ops.mul _ _ _ _ _ hD s.ops.half (singleton hu))
  split at hc
  · rename_i cond
    cases Option.some.inj hc
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp cond
    exact ⟨_,hx,(s.lt _ _ _ _ hl hx).mp a,(s.lt _ _ _ _ hx hu).mp b⟩
  split at hc <;> try contradiction
  rename_i cond
  cases Option.some.inj hc
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp cond
  exact ⟨_,hy,(s.lt _ _ _ _ hl hy).mp a,(s.lt _ _ _ _ hy hu).mp b⟩

/-- The two closed children overlap on the whole cut face. All other
coordinates retain their independent quantifiers. -/
theorem split_domain (s : Valid decode e) (hx : (domain decode X).Nonempty)
    (hc : cut e (X i) = some v) :
    (domain decode (lower X i v)).Nonempty ∧ (domain decode (upper X i v)).Nonempty ∧
    domain decode X = domain decode (lower X i v) ∪ domain decode (upper X i v) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨l,u,hl,hu,_⟩ := hx i
  obtain ⟨c,he,lc,cu⟩ := cut_sound s hl hu hc
  let y := Function.update x i c
  refine ⟨⟨y,?_⟩,⟨y,?_⟩,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [lower,↓reduceIte,y,Function.update_self]
      exact ⟨l,c,hl,he,lc.le,le_rfl⟩
    · simpa [lower,hj,y] using hx j
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [upper,↓reduceIte,y,Function.update_self]
      exact ⟨c,u,he,hu,le_rfl,cu.le⟩
    · simpa [upper,hj,y] using hx j
  ext z
  constructor
  · intro hz
    obtain ⟨a,b,ha,hb,lo,hi⟩ := hz i
    rcases le_total (z i) c with h | h
    · left
      intro j
      by_cases hj : j = i
      · subst j
        simp only [lower,↓reduceIte]
        exact ⟨a,c,ha,he,lo,h⟩
      · simpa [lower,hj] using hz j
    · right
      intro j
      by_cases hj : j = i
      · subst j
        simp only [upper,↓reduceIte]
        exact ⟨c,b,he,hb,h,hi⟩
      · simpa [upper,hj] using hz j
  · rintro (hz | hz) j
    · by_cases hj : j = i
      · subst j
        obtain ⟨a,b,ha,hb,lo,hi⟩ := hz i
        simp only [lower,↓reduceIte] at ha hb
        cases Option.some.inj (he.symm.trans hb)
        exact ⟨a,u,ha,hu,lo,hi.trans cu.le⟩
      · simpa [lower,hj] using hz j
    · by_cases hj : j = i
      · subst j
        obtain ⟨a,b,ha,hb,lo,hi⟩ := hz i
        simp only [upper,↓reduceIte] at ha hb
        cases Option.some.inj (he.symm.trans ha)
        exact ⟨l,b,hl,hb,lc.le.trans lo,hi⟩
      · simpa [upper,hj] using hz j

def Evidence (decode : F → Option ℝ) (w : Witness F) (l u : ℝ) : Prop :=
  ∃ a b, decode w.minUpper = some a ∧ decode w.maxLower = some b ∧ l ≤ a ∧ b ≤ u

/-- Evidence is valid against every competing enclosure. This avoids
assuming a vertex formula or even attainment of the extrema. -/
structure Sound (decode : F → Option ℝ) (ok : (Fin n → ℝ) → Prop)
    (f : (Fin n → ℝ) → Q → ℝ) (X : Box F n) (G : Table F Q) : Prop where
  valid : ∀ x ∈ domain decode X, ok x
  bounds : ∀ x ∈ domain decode X, ∀ q, Contains decode (G q).box (f x q)
  evidence : ∀ q l u, (∀ x ∈ domain decode X, f x q ∈ Set.Icc l u) →
    Evidence decode (G q).evidence l u

def EvalSound (decode : F → Option ℝ) (ok : (Fin n → ℝ) → Prop)
    (f : (Fin n → ℝ) → Q → ℝ) (eval : Box F n → Option (Q → Bounds F)) : Prop :=
  ∀ X G, eval X = some G → ∀ x ∈ domain decode X, ok x ∧ ∀ q, Contains decode (G q) (f x q)

variable {eval : Box F n → Option (Q → Bounds F)}
    {plan : Box F n → Option (Table F Q) → Option (Fin n)}

private theorem pool_sound (s : Valid decode e) {l u : ℝ} {a b : Witness F}
    (ha : Evidence decode a l u) (hb : Evidence decode b l u) :
    Evidence decode (pool e a b) l u := by
  obtain ⟨x,y,hx,hy,lx,yu⟩ := ha
  obtain ⟨r,t,hr,ht,lr,tu⟩ := hb
  exact ⟨_,_,s.ops.mn _ _ _ _ hx hr,s.ops.mx _ _ _ _ hy ht,le_min lx lr,max_le yu tu⟩

private theorem evidence_of_mem {l u x : ℝ} {B : Bounds F}
    (h : Contains decode B x) (hx : x ∈ Set.Icc l u) :
    Evidence decode ⟨B.hi,B.lo⟩ l u := by
  obtain ⟨a,b,ha,hb,ax,xb⟩ := h
  exact ⟨b,a,hb,ha,hx.1.trans xb,ax.trans hx.2⟩

private theorem corner (hx : (domain decode X).Nonempty) (side : Fin n → Bool) :
    ∃ z ∈ domain decode X, z ∈ domain decode (cornerAt X side) := by
  obtain ⟨x,hx⟩ := hx
  have ex (i : Fin n) : ∃ t, Contains decode (X i) t ∧
      Contains decode (point (if side i then (X i).hi else (X i).lo)) t := by
    obtain ⟨l,u,hl,hu,lo,hi⟩ := hx i
    cases side i
    · exact ⟨l,⟨_,_,hl,hu,le_rfl,lo.trans hi⟩,singleton hl⟩
    · exact ⟨u,⟨_,_,hl,hu,lo.trans hi,le_rfl⟩,singleton hu⟩
  choose z hz using ex
  exact ⟨z,fun i => (hz i).1,fun i => (hz i).2⟩

theorem assess_sound (s : Valid decode e) (se : EvalSound decode ok f eval)
    (hx : (domain decode X).Nonempty) (hr : assess e eval X = some P) :
    Sound decode ok f X P := by
  simp only [assess,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i G hG
  cases Option.some.inj hr
  refine ⟨fun x h => (se X G hG x h).1,fun x h => (se X G hG x h).2,?_⟩
  intro q l u h
  have aux {Y : Box F n} {w : Witness F} (hw : Evidence decode w l u)
      (hy : ∃ z ∈ domain decode X, z ∈ domain decode Y) :
      Evidence decode (observe e w q (eval Y)) l u := by
    cases hY : eval Y with
    | none => exact hw
    | some H =>
      obtain ⟨z,hz,hz'⟩ := hy
      exact pool_sound s hw (evidence_of_mem ((se Y H hY z hz').2 q) (h z hz))
  have ⟨x,hx'⟩ := hx
  have hw := evidence_of_mem ((se X G hG x hx').2 q) (h x hx')
  have h0 := aux (aux hw (corner hx (fun _ => false))) (corner hx (fun _ => true))
  split
  · exact aux (aux h0 (corner hx (fun i => i.val % 2 == 0))) (corner hx (fun i => i.val % 2 == 1))
  · exact h0

private theorem meet_region (s : Valid decode e) {p r : Cell F} {x : ℝ}
    (hp : Contains decode p.box x) (hr : Contains decode r.box x) :
    region decode (meet e p r).box = region decode p.box ∩ region decode r.box := by
  obtain ⟨a,b,ha,hb,_⟩ := hp
  obtain ⟨c,d,hc,hd,_⟩ := hr
  ext z
  constructor
  · rintro ⟨l,u,hl,hu,lo,hi⟩
    cases Option.some.inj ((s.ops.mx _ _ _ _ ha hc).symm.trans hl)
    cases Option.some.inj ((s.ops.mn _ _ _ _ hb hd).symm.trans hu)
    exact ⟨⟨_,_,ha,hb,(le_max_left _ _).trans lo,hi.trans (min_le_left _ _)⟩,
      ⟨_,_,hc,hd,(le_max_right _ _).trans lo,hi.trans (min_le_right _ _)⟩⟩
  · rintro ⟨⟨l,u,hl,hu,lo,hi⟩,⟨r,t,hr,ht,lr,tu⟩⟩
    exact ⟨_,_,s.ops.mx _ _ _ _ hl hr,s.ops.mn _ _ _ _ hu ht,max_le lo lr,le_min hi tu⟩

private theorem join_sound (s : Valid decode e) (hy : (domain decode Y).Nonempty)
    (hz : (domain decode Z).Nonempty) (eq : domain decode X = domain decode Y ∪ domain decode Z)
    (hl : Sound decode ok f Y L) (hr : Sound decode ok f Z R) :
    Sound decode ok f X (fun q => join e (L q) (R q)) := by
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  constructor
  · intro x hx
    rw [eq] at hx
    exact hx.elim (hl.valid x) (hr.valid x)
  · intro x hx q
    rw [eq] at hx
    rcases hx with hx | hx
    · exact (DirectedRefinement.join s.ops (hl.bounds x hx q) (hr.bounds z hz q)).1
    · exact (DirectedRefinement.join s.ops (hl.bounds y hy q) (hr.bounds x hx q)).2
  · intro q l u h
    rw [eq] at h
    exact pool_sound s (hl.evidence q l u fun x h' => h x (.inl h'))
      (hr.evidence q l u fun x h' => h x (.inr h'))

private theorem meet_sound (s : Valid decode e) (hp : Sound decode ok f X P)
    (hr : Sound decode ok f X R) : Sound decode ok f X (fun q => meet e (P q) (R q)) := by
  refine ⟨hp.valid,?_,fun q l u h => pool_sound s (hp.evidence q l u h) (hr.evidence q l u h)⟩
  intro x hx q
  have a := hp.bounds x hx q
  have b := hr.bounds x hx q
  change f x q ∈ region decode (meet e (P q) (R q)).box
  rw [meet_region s a b]
  exact ⟨a,b⟩

def Safe (decode : F → Option ℝ) (ok : (Fin n → ℝ) → Prop)
    (f : (Fin n → ℝ) → Q → ℝ) (X : Box F n) (p : Option (Table F Q)) : Prop :=
  ∀ G, p = some G → Sound decode ok f X G

private theorem merge_sound (s : Valid decode e) (hy : (domain decode Y).Nonempty)
    (hz : (domain decode Z).Nonempty) (eq : domain decode X = domain decode Y ∪ domain decode Z)
    {p l r : Option (Table F Q)} (hp : Safe decode ok f X p)
    (hl : Safe decode ok f Y l) (hr : Safe decode ok f Z r) :
    Safe decode ok f X (merge e p l r) := by
  cases l with
  | none => exact hp
  | some L =>
    cases r with
    | none => exact hp
    | some R =>
      have child := join_sound s hy hz eq (hl L rfl) (hr R rfl)
      intro G hg
      cases p with
      | none => cases Option.some.inj hg; exact child
      | some P => cases Option.some.inj hg; exact meet_sound s (hp P rfl) child

theorem walk_sound (s : Valid decode e) (se : EvalSound decode ok f eval)
    (hx : (domain decode X).Nonempty) (d : ℕ) :
    Safe decode ok f X (walk e eval plan d X) := by
  induction d generalizing X with
  | zero => exact fun _ h => assess_sound s se hx h
  | succ d ih =>
    have base : Safe decode ok f X (assess e eval X) := fun _ h => assess_sound s se hx h
    simp only [walk,Bind.bind,Pure.pure]
    split
    · rename_i i _
      split
      · rename_i v hv
        obtain ⟨hy,hz,eq⟩ := split_domain s hx hv
        exact merge_sound s hy hz eq base (ih hy) (ih hz)
      · exact base
    · exact base

/-- No other real enclosure over the full box can improve either endpoint
by more than ε. For the infimum and supremum this gives absolute error. -/
theorem remaining (s : Valid decode e) {tol : F} {ε : ℝ} (ht : decode tol = some ε)
    (hn : 0 ≤ ε) (hx : (domain decode X).Nonempty) (hp : Sound decode ok f X P)
    (q : Q) (hc : certified e tol (P q) = true) :
    ∃ l u, decode (P q).box.lo = some l ∧ decode (P q).box.hi = some u ∧
      ∀ l' u' : ℝ, (∀ x ∈ domain decode X, f x q ∈ Set.Icc l' u') →
        l' - l ≤ ε ∧ u - u' ≤ ε := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨l,u,hl,hu,_⟩ := hp.bounds x hx q
  refine ⟨l,u,hl,hu,?_⟩
  intro l' u' h
  obtain ⟨a,b,ha,hb,la,bu⟩ := hp.evidence q l' u' h
  simp only [certified,CertifiedGradient.check,Bind.bind,Pure.pure] at hc
  cases hgap : CertifiedGradient.gapOK e tol (P q).evidence.minUpper (P q).box.lo <;>
    simp [hgap] at hc
  exact ⟨(sub_le_sub la (le_refl l)).trans (CertifiedGradient.gapOK_sound s ht hn ha hl hgap),
    (sub_le_sub_left bu u).trans (CertifiedGradient.gapOK_sound s ht hn hu hb hc)⟩

theorem network_sound (s : Valid decode e)
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} (p : Params n h k) (t : ℝ)
    (hw : ∀ j i, decode (W j i) = some (p.1.1 j i))
    (hb : ∀ j, decode (b j) = some (p.1.2 j))
    (hu : ∀ l j, decode (U l j) = some (p.2.1 l j))
    (hd : ∀ l, decode (d l) = some (p.2.2.1 l))
    (hv : ∀ l, decode (v l) = some (p.2.2.2.1 l))
    (hc : decode c = some p.2.2.2.2) (ht : decode T = some t) :
    EvalSound decode (fun x => HasFDerivAt (loss x t) (pairing (gradient p x t)) p)
      (fun x (q : Coord n h k) => q.get (gradient p x t)) (evaluate e W b U d v c T) := by
  intro X G hg x hx
  simp only [evaluate,Bind.bind,Pure.pure] at hg
  obtain ⟨g,he,rfl⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨deriv,hW,hB,hU,hD,hV,hC⟩ := DirectedTwoHidden.run_encloses s.ops.add s.ops.mul
    s.ops.sub s.ops.mx s.lt s.zero s.cert p x t hw hb hu hd hv hc hx ht he
  refine ⟨deriv,?_⟩
  rintro (⟨j,i⟩ | ⟨j⟩ | ⟨l,j⟩ | ⟨l⟩ | ⟨l⟩ | _)
  · exact hW j i
  · exact hB j
  · exact hU l j
  · exact hD l
  · exact hV l
  · exact hC

/-- Once a cover succeeds the next cap must still succeed. -/
def Improves (decode : F → Option ℝ) (p r : Option (Table F Q)) : Prop :=
  ∀ G, p = some G → ∃ H, r = some H ∧ ∀ q, region decode (H q).box ⊆ region decode (G q).box

private theorem same (p : Option (Table F Q)) : Improves decode p p :=
  fun G h => ⟨G,h,fun _ => Set.Subset.rfl⟩

private theorem merge_le (s : Valid decode e) (hy : (domain decode Y).Nonempty)
    (hz : (domain decode Z).Nonempty) (eq : domain decode X = domain decode Y ∪ domain decode Z)
    {p l r : Option (Table F Q)} (hp : Safe decode ok f X p)
    (hl : Safe decode ok f Y l) (hr : Safe decode ok f Z r) :
    Improves decode p (merge e p l r) := by
  intro G hg
  subst p
  cases l with
  | none => exact same _ _ rfl
  | some L =>
    cases r with
    | none => exact same _ _ rfl
    | some R =>
      have child := join_sound s hy hz eq (hl L rfl) (hr R rfl)
      obtain ⟨x,hx⟩ := hy
      have hx' : x ∈ domain decode X := eq.symm ▸ (show x ∈ domain decode Y ∪ domain decode Z from .inl hx)
      refine ⟨_,rfl,fun q => ?_⟩
      have hm := meet_region s ((hp G rfl).bounds x hx' q) (child.bounds x hx' q)
      exact hm.subset.trans Set.inter_subset_left

private theorem merge_mono (s : Valid decode e) (hy : (domain decode Y).Nonempty)
    (hz : (domain decode Z).Nonempty) (eq : domain decode X = domain decode Y ∪ domain decode Z)
    {p l r l' r' : Option (Table F Q)} (hp : Safe decode ok f X p)
    (hl : Safe decode ok f Y l) (hr : Safe decode ok f Z r)
    (hl' : Safe decode ok f Y l') (hr' : Safe decode ok f Z r')
    (il : Improves decode l l') (ir : Improves decode r r') :
    Improves decode (merge e p l r) (merge e p l' r') := by
  cases l with
  | none => exact merge_le s hy hz eq hp hl' hr'
  | some L =>
    cases r with
    | none => exact merge_le s hy hz eq hp hl' hr'
    | some R =>
      obtain ⟨M,hm,hml⟩ := il L rfl
      obtain ⟨N,hn,hnr⟩ := ir R rfl
      subst l' r'
      have old := join_sound s hy hz eq (hl L rfl) (hr R rfl)
      have new := join_sound s hy hz eq (hl' M rfl) (hr' N rfl)
      obtain ⟨y,hy⟩ := hy
      obtain ⟨z,hz⟩ := hz
      have sub (q : Q) := AdaptiveGradient.hull_mono s ((hl' M rfl).bounds y hy q)
        ((hr' N rfl).bounds z hz q) (hml q) (hnr q)
      intro G hG
      cases Option.some.inj hG
      refine ⟨_,rfl,fun q => ?_⟩
      cases p with
      | none => exact sub q
      | some P =>
        have hx : y ∈ domain decode X := by rw [eq]; exact .inl hy
        have h := (hp P rfl).bounds y hx q
        have a := meet_region s h (new.bounds y hx q)
        have b := meet_region s h (old.bounds y hx q)
        exact a.subset.trans ((Set.inter_subset_inter Set.Subset.rfl (sub q)).trans b.symm.subset)

theorem nested (s : Valid decode e) (se : EvalSound decode ok f eval)
    (hx : (domain decode X).Nonempty) (d : ℕ) :
    Improves decode (walk e eval plan d X) (walk e eval plan (d+1) X) := by
  induction d generalizing X with
  | zero =>
    simp only [walk,Bind.bind,Pure.pure]
    split
    · split
      · rename_i v hv
        obtain ⟨hy,hz,eq⟩ := split_domain s hx hv
        exact merge_le s hy hz eq (walk_sound (plan := plan) s se hx 0)
          (walk_sound (plan := plan) s se hy 0) (walk_sound (plan := plan) s se hz 0)
      · exact same _
    · exact same _
  | succ d ih =>
    conv => rhs; rw [walk]
    conv => lhs; rw [walk]
    simp only [Bind.bind,Pure.pure]
    split
    · split
      · rename_i v hv
        obtain ⟨hy,hz,eq⟩ := split_domain s hx hv
        exact merge_mono s hy hz eq (walk_sound (plan := plan) s se hx 0)
          (walk_sound s se hy d) (walk_sound s se hz d) (walk_sound s se hy (d+1))
          (walk_sound s se hz (d+1)) (ih hy) (ih hz)
      · exact same _
    · exact same _

def Accurate (decode : F → Option ℝ) (B : Bounds F) (values : Set ℝ) (ε : ℝ) : Prop :=
  ∃ l u, decode B.lo = some l ∧ decode B.hi = some u ∧
    sInf values - l ∈ Set.Icc (0:ℝ) ε ∧ u - sSup values ∈ Set.Icc (0:ℝ) ε

theorem accurate (s : Valid decode e) {tol : F} {ε : ℝ} (ht : decode tol = some ε)
    (hn : 0 ≤ ε) (hx : (domain decode X).Nonempty) (hp : Sound decode ok f X P)
    (q : Q) (hc : certified e tol (P q) = true) :
    Accurate decode (P q).box ((fun x => f x q) '' domain decode X) ε := by
  obtain ⟨l,u,hl,hu,other⟩ := remaining s ht hn hx hp q hc
  let V := (fun x => f x q) '' domain decode X
  have bounds : ∀ y ∈ V, y ∈ Set.Icc l u := by
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨a,b,ha,hb,h⟩ := hp.bounds x hx q
    cases Option.some.inj (hl.symm.trans ha)
    cases Option.some.inj (hu.symm.trans hb)
    exact h
  have ne : V.Nonempty := hx.image _
  have low : l ∈ lowerBounds V := fun y hy => (bounds y hy).1
  have high : u ∈ upperBounds V := fun y hy => (bounds y hy).2
  obtain ⟨lg,ug⟩ := other (sInf V) (sSup V) (fun x h =>
    ⟨csInf_le ⟨l,low⟩ ⟨x,h,rfl⟩,le_csSup ⟨u,high⟩ ⟨x,h,rfl⟩⟩)
  exact ⟨_,_,hl,hu,⟨sub_nonneg.mpr (le_csInf ne low),lg⟩,
    ⟨sub_nonneg.mpr (csSup_le ne high),ug⟩⟩

/-- All six blocks of the total derivative over every independently
varying real input. A successful bit controls absolute endpoint error
relative to the full box, without a corner-extrema assumption. -/
theorem enclose_sound (s : Valid decode e)
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} (p : Params n h k) (t : ℝ)
    (hw : ∀ j i, decode (W j i) = some (p.1.1 j i))
    (hb : ∀ j, decode (b j) = some (p.1.2 j))
    (hu : ∀ l j, decode (U l j) = some (p.2.1 l j))
    (hd : ∀ l, decode (d l) = some (p.2.2.1 l))
    (hv : ∀ l, decode (v l) = some (p.2.2.2.1 l))
    (hc : decode c = some p.2.2.2.2) (ht : decode T = some t)
    {plan : Box F n → Option (Table F (Coord n h k)) → Option (Fin n)}
    {cap : ℕ} {G : Table F (Coord n h k)}
    (hr : walk e (evaluate e W b U d v c T) plan cap X = some G)
    {tol : F} {ε : ℝ} (he : decode tol = some ε) (hn : 0 ≤ ε)
    {x : Fin n → ℝ} (hx : x ∈ domain decode X) :
    HasFDerivAt (loss x t) (pairing (gradient p x t)) p ∧
    ∀ q, Contains decode (G q).box (q.get (gradient p x t)) ∧
      (certified e tol (G q) = true → Accurate decode (G q).box
        ((fun y => q.get (gradient p y t)) '' domain decode X) ε) := by
  have se := network_sound s p t hw hb hu hd hv hc ht
  have hG := walk_sound (plan := plan) s se ⟨x,hx⟩ cap G hr
  exact ⟨hG.valid x hx,fun q => ⟨hG.bounds x hx q,accurate s he hn ⟨x,hx⟩ hG q⟩⟩

end GeneralizedIntervalArithmetic.GradientBox
