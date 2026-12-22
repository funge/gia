import CertifiedGradientProgram
import AdaptiveGradient

namespace GeneralizedIntervalArithmetic.CertifiedGradient
open HardwareAddition DirectedGradient DirectedRefinement GradientLine
open HardwareAffine (Form)
open AdaptiveGradient (Encloses left right restrict restrict_values tighten_spec region)
open ReluTwoHidden (loss pairing gradient)

variable {F : Type} {e : Engine F Id} {decode : F → Option ℝ} {tol : F} {ε : ℝ}
    {I J : Form F} {P : Bounds F} {a b : QAffine} {A : QInterval} {w : Witness F}

/-- The reference interval is always the range on the original line.
A child may have both its extrema strictly inside that range. -/
def Within (A : QInterval) (a b : QAffine) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, A.Contains (a.value t * b.value t)

def Evidence (decode : F → Option ℝ) (A : QInterval) (w : Witness F) : Prop :=
  ∃ l u, decode w.minUpper = some l ∧ decode w.maxLower = some u ∧
    (A.lo : ℝ) ≤ l ∧ u ≤ (A.hi : ℝ)

/-- One-sided inequalities compose under hull even for cells whose
enclosures exclude one or both global extrema. -/
def Gaps (decode : F → Option ℝ) (A : QInterval) (ε : ℝ) (P : Bounds F) : Prop :=
  ∃ l u, decode P.lo = some l ∧ decode P.hi = some u ∧
    (A.lo : ℝ) - l ≤ ε ∧ u - (A.hi : ℝ) ≤ ε

def Spec (decode : F → Option ℝ) (A : QInterval) (ε : ℝ) (a b : QAffine) (r : Result F) : Prop :=
  Encloses decode r.box a b ∧ (r.certified = true → Gaps decode A ε r.box) ∧
    Evidence decode A r.evidence

theorem gapOK_sound (s : Valid decode e) (ht : decode tol = some ε) (hn : 0 ≤ ε)
    {x y : F} {r t : ℝ} (hx : decode x = some r) (hy : decode y = some t)
    (h : gapOK e tol x y = true) : r - t ≤ ε := by
  simp only [gapOK, Bind.bind, Pure.pure] at h
  split at h
  · rename_i he
    have hle : r ≤ t := by
      by_contra! hlt
      simp [(s.lt _ _ _ _ hy hx).mpr hlt] at he
    exact (sub_nonpos.mpr hle).trans hn
  split at h <;> try contradiction
  rename_i T hT
  obtain ⟨_,u,_,hu,_,hub⟩ := s.ops.sub _ _ _ r t hT
    ⟨_,_,hx,hx,le_rfl,le_rfl⟩ ⟨_,_,hy,hy,le_rfl,le_rfl⟩
  apply hub.trans
  by_contra! hlt
  simp [(s.lt _ _ _ _ ht hu).mpr hlt] at h

theorem check_sound (s : Valid decode e) (ht : decode tol = some ε) (hn : 0 ≤ ε)
    (hp : Encloses decode P a b) (hw : Evidence decode A w)
    (hc : check e tol P w = true) : Gaps decode A ε P := by
  obtain ⟨l,u,hl,hu,_⟩ := hp 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨x,y,hx,hy,hmin,hmax⟩ := hw
  simp only [check, Bind.bind, Pure.pure] at hc
  cases h : gapOK e tol w.minUpper P.lo <;> simp [h] at hc
  exact ⟨_,_,hl,hu,(sub_le_sub hmin (le_refl l)).trans (gapOK_sound s ht hn hx hl h),
    (sub_le_sub_left hmax u).trans (gapOK_sound s ht hn hu hy hc)⟩

private theorem sample_sound (s : Valid decode e) (hw : Evidence decode A w)
    {B D : Bounds F} {x y : ℝ} (hx : Contains decode B x) (hy : Contains decode D y)
    (ha : A.Contains (x*y)) : Evidence decode A (sample e w B D) := by
  simp only [sample,Bind.bind,Pure.pure]
  cases h : e.mul B D with
  | none => exact hw
  | some V =>
    obtain ⟨l,u,hl,hu,hmin,hmax⟩ := hw
    obtain ⟨r,t,hr,ht,hlo,hhi⟩ := s.ops.mul _ _ _ _ _ h hx hy
    exact ⟨_,_,s.ops.mn _ _ _ _ hl ht,s.ops.mx _ _ _ _ hu hr,
      le_min hmin (ha.1.trans hhi), max_le hmax (hlo.trans ha.2)⟩

private theorem initial_sound (s : Valid decode e) (ha : Covers decode I a)
    (hb : Covers decode J b) (hp : Encloses decode P a b) (h : Within A a b) :
    Evidence decode A (initial e I J P) := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨l,u,hl,hu,llo,uhi⟩ := hp 0 h0
  have hw : Evidence decode A ⟨P.hi,P.lo⟩ :=
    ⟨u,l,hu,hl,(h 0 h0).1.trans uhi,llo.trans (h 0 h0).2⟩
  simp only [initial, Bind.bind, Pure.pure]
  split
  · exact hw
  apply sample_sound s (sample_sound s hw ha.1 hb.1 ?_) ha.2 hb.2
  · simpa [QAffine.value] using h 1 ⟨zero_le_one,le_rfl⟩
  · simpa [QAffine.value] using h 0 h0

private theorem probe_sound (s : Valid decode e) (ha : Covers decode I a)
    (hb : Covers decode J b) (h : Within A a b) (hw : Evidence decode A w)
    {C : Cut F} (hc : probe e I J w = some C) :
    Contains decode C.a (mid a) ∧ Contains decode C.b (mid b) ∧
    Evidence decode A C.witness := by
  simp only [probe,Bind.bind,Pure.pure] at hc
  split at hc <;> try contradiction
  rename_i X hX
  split at hc <;> try contradiction
  rename_i Y hY
  cases Option.some.inj hc
  have ma := midpoint_sound s.ops ha hX
  have mb := midpoint_sound s.ops hb hY
  refine ⟨ma,mb,sample_sound s hw ma mb ?_⟩
  have eq (q : QAffine) : ((mid q : ℚ) : ℝ) = q.value (1/2) := by
    simp [mid,QAffine.value]
    ring
  rw [eq,eq]
  exact h _ ⟨by norm_num,by norm_num⟩

private theorem combine_evidence (s : Valid decode e) {L R : Result F}
    (hl : Evidence decode A L.evidence) (hr : Evidence decode A R.evidence) :
    Evidence decode A (combine e L R).evidence := by
  obtain ⟨l,u,el,eu,ll,uu⟩ := hl
  obtain ⟨r,t,er,et,lr,ut⟩ := hr
  exact ⟨_,_,s.ops.mn _ _ _ _ el er,s.ops.mx _ _ _ _ eu et,le_min ll lr,max_le uu ut⟩

private theorem combine_sound (s : Valid decode e) {L R : Result F}
    (hl : Spec decode A ε (left a) (left b) L) (hr : Spec decode A ε (right a) (right b) R) :
    Spec decode A ε a b (combine e L R) := by
  refine ⟨halves_sound s.ops (a := a) (b := b) hl.1 hr.1,?_,combine_evidence s hl.2.2 hr.2.2⟩
  intro hc
  obtain ⟨cl,cr⟩ := Bool.and_eq_true _ _ |>.mp hc
  obtain ⟨l,u,el,eu,ll,uu⟩ := hl.2.1 cl
  obtain ⟨r,t,er,et,lr,ut⟩ := hr.2.1 cr
  refine ⟨_,_,s.ops.mn _ _ _ _ el er,s.ops.mx _ _ _ _ eu et,?_,?_⟩
  · rcases le_total l r with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · rcases le_total u t with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

/-- All witnesses refer to the original domain. Each child may therefore
stop using a value sampled outside its own half of the line. -/
theorem walk_sound (s : Valid decode e) (ht : decode tol = some ε) (hn : 0 ≤ ε)
    (ha : Covers decode I a) (hb : Covers decode J b) (hp : Encloses decode P a b)
    (h : Within A a b) (hw : Evidence decode A w) (d : ℕ) :
    Spec decode A ε a b (walk e tol d I J P w) := by
  induction d generalizing a b I J P w with
  | zero => exact ⟨hp,by simp [walk,Pure.pure],hw⟩
  | succ d ih =>
    have hq := (tighten_spec s ha hb hp).1
    simp only [walk,Bind.bind,Pure.pure]
    cases hc : probe e I J w with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      split
      · rename_i ok
        exact ⟨hq,fun _ => check_sound s ht hn hq hw ok,hw⟩
      · exact ⟨hq,by simp,hw⟩
    | some C =>
      obtain ⟨ma,mb,hv⟩ := probe_sound s ha hb h hw hc
      simp only [Option.map_some, Option.getD_some]
      split
      · rename_i ok
        exact ⟨hq,fun _ => check_sound s ht hn hq hv ok,hv⟩
      · have sub := restrict_values (pred := A.Contains) h
        apply combine_sound s
        · exact ih (I := ⟨I.atZero,C.a⟩) (J := ⟨J.atZero,C.b⟩)
            (a := left a) (b := left b) ⟨ha.1,ma⟩ ⟨hb.1,mb⟩ (restrict hq).1 sub.1 hv
        · exact ih (I := ⟨C.a,I.atOne⟩) (J := ⟨C.b,J.atOne⟩)
            (a := right a) (b := right b) ⟨ma,ha.2⟩ ⟨mb,hb.2⟩ (restrict hq).2 sub.2 hv

theorem search_sound (s : Valid decode e) (ht : decode tol = some ε)
    (ha : Covers decode I a) (hb : Covers decode J b)
    {cap : ℕ} {r : Result F} (hr : search e tol I J cap = some r) :
    Spec decode (GradientProduct.range a b) ε a b r := by
  simp only [search,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i htol
  have hn : 0 ≤ ε := le_of_not_gt fun h => htol ((s.lt _ _ _ _ ht s.zero).mpr h)
  split at hr <;> try contradiction
  rename_i B hB
  have h : Within (GradientProduct.range a b) a b := GradientProduct.encloses a b
  have hp : Encloses decode B a b := DirectedGradient.product_sound s ha hb hB
  have hw := initial_sound s ha hb hp h
  split at hr
  · rename_i ok
    cases Option.some.inj hr
    exact ⟨hp,fun _ => check_sound s ht hn hp hw ok,hw⟩
  · cases Option.some.inj hr
    exact walk_sound s ht hn ha hb hp h hw cap

/-- Both endpoints are within absolute tolerance of the attained extrema.
For zero tolerance this forces the exact range. -/
def Accurate (decode : F → Option ℝ) (A : QInterval) (ε : ℝ) (P : Bounds F) : Prop :=
  ∃ l u, decode P.lo = some l ∧ decode P.hi = some u ∧
    (A.lo : ℝ) - l ∈ Set.Icc (0:ℝ) ε ∧ u - (A.hi : ℝ) ∈ Set.Icc (0:ℝ) ε

theorem accurate (h : Spec decode A ε a b r)
    (he : GradientWidth.Exact (Set.Icc (0:ℝ) 1) (GradientProduct.value a b) A)
    (hc : r.certified = true) : Accurate decode A ε r.box := by
  obtain ⟨l,u,hl,hu,lg,ug⟩ := h.2.1 hc
  have bounds (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      l ≤ GradientProduct.value a b t ∧ GradientProduct.value a b t ≤ u := by
    obtain ⟨x,y,hx,hy,hxy⟩ := h.1 t ht
    cases Option.some.inj (hl.symm.trans hx)
    cases Option.some.inj (hu.symm.trans hy)
    exact hxy
  obtain ⟨x,hx,ex⟩ := he.lower
  obtain ⟨y,hy,ey⟩ := he.upper
  exact ⟨l,u,hl,hu,⟨sub_nonneg.mpr ((bounds x hx).1.trans_eq ex),lg⟩,
    ⟨sub_nonneg.mpr (ey.symm.trans_le (bounds y hy).2),ug⟩⟩

/-- Even an enclosure computed at higher precision cannot move either
endpoint inward by more than the certified tolerance. -/
theorem remaining {f : ℝ → ℝ} (h : Accurate decode A ε P)
    (he : GradientWidth.Exact (Set.Icc (0:ℝ) 1) f A)
    {l u l' u' : ℝ} (hl : decode P.lo = some l) (hu : decode P.hi = some u)
    (other : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ∈ Set.Icc l' u') :
    l' - l ≤ ε ∧ u - u' ≤ ε := by
  obtain ⟨i,j,hi,hj,hlo,hhi⟩ := h
  cases Option.some.inj (hl.symm.trans hi)
  cases Option.some.inj (hu.symm.trans hj)
  obtain ⟨x,hx,ex⟩ := he.lower
  obtain ⟨y,hy,ey⟩ := he.upper
  exact ⟨(sub_le_sub ((other x hx).1.trans_eq ex) (le_refl l)).trans hlo.2,
    (sub_le_sub_left (ey.symm.trans_le (other y hy).2) u).trans hhi.2⟩

private theorem finish_box (e : Engine F Id) (tol : F) (r : Result F) :
    (finish e tol r).box = r.box := by
  simp only [finish,Bind.bind,Pure.pure]
  split <;> rfl

theorem run_sound (s : Valid decode e) (ht : decode tol = some ε)
    (ha : Covers decode I a) (hb : Covers decode J b)
    {cap : ℕ} {r : Result F} (hr : run e tol I J cap = some r) :
    Spec decode (GradientProduct.range a b) ε a b r := by
  simp only [run,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i B hB
  cases Option.some.inj hr
  have h := search_sound s ht ha hb hB
  have hn : 0 ≤ ε := by
    by_contra! hneg
    simp [search,(s.lt _ _ _ _ ht s.zero).mpr hneg] at hB
  simp only [finish,Bind.bind,Pure.pure]
  split
  · exact h
  · exact ⟨h.1,fun ok => check_sound s ht hn h.1 h.2.2 ok,h.2.2⟩

theorem enclose_sound {n h k : ℕ} {L : Line n h k}
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} {X : Fin n → Form F} {G : Factors F n h k}
    (s : Valid decode e) (htol : decode tol = some ε) (m : Represents decode L W b U d v c X T)
    (hg : factors e W b U d v c X T = some G) (q : Coord n h k) {cap : ℕ} {r : Result F}
    (hr : run e tol (G q).1 (G q).2 cap = some r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasFDerivAt (loss (L.input t) L.target)
      (pairing (gradient L.params (L.input t) L.target)) L.params ∧
    Contains decode r.box (L.coeff q t) ∧
    (r.certified = true → Accurate decode
      (GradientProduct.range (L.factors q).1 (L.factors q).2) ε r.box) := by
  obtain ⟨safe,h⟩ := factors_sound s m hg
  obtain ⟨deriv,eq⟩ := L.factors_sound safe ht
  have hs := run_sound s htol (h q).1 (h q).2 hr
  rw [eq q]
  exact ⟨deriv,hs.1 t ht,accurate hs (GradientProduct.exact_range _ _)⟩

/-- More fuel preserves a successful certificate verbatim. Otherwise
the enclosure can only shrink. -/
def Improves (decode : F → Option ℝ) (old new : Result F) : Prop :=
  region decode new.box ⊆ region decode old.box ∧ (old.certified = true → new = old)

private theorem same (decode : F → Option ℝ) (r : Result F) : Improves decode r r :=
  ⟨Set.Subset.rfl,fun _ => rfl⟩

private theorem combine_improves (s : Valid decode e) {L R M N : Result F}
    {x y : ℝ} (hx : Contains decode M.box x) (hy : Contains decode N.box y)
    (hl : Improves decode L M) (hr : Improves decode R N) :
    Improves decode (combine e L R) (combine e M N) := by
  refine ⟨AdaptiveGradient.hull_mono s hx hy hl.1 hr.1,?_⟩
  intro h
  obtain ⟨cl,cr⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [hl.2 cl,hr.2 cr]

theorem walk_nested (s : Valid decode e) (ht : decode tol = some ε) (hn : 0 ≤ ε)
    (ha : Covers decode I a) (hb : Covers decode J b) (hp : Encloses decode P a b)
    (h : Within A a b) (hw : Evidence decode A w) (d : ℕ) :
    Improves decode (walk e tol d I J P w) (walk e tol (d+1) I J P w) := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  induction d generalizing I J a b P w with
  | zero =>
    obtain ⟨hq,sub⟩ := tighten_spec s ha hb hp
    refine ⟨?_,by simp [walk,Pure.pure]⟩
    simp only [walk,Bind.bind,Pure.pure]
    split
    · exact sub
    · split
      · exact AdaptiveGradient.hull_least s (hq 0 h0) (hq 0 h0) sub sub
      · exact sub
  | succ d ih =>
    conv => rhs; rw [walk]
    conv => lhs; rw [walk]
    simp only [Bind.bind,Pure.pure]
    cases hc : probe e I J w with
    | none => split <;> exact same _ _
    | some C =>
      split
      · exact same _ _
      · have hq := (tighten_spec s ha hb hp).1
        obtain ⟨ma,mb,hv⟩ := probe_sound s ha hb h hw hc
        have sub := restrict_values (pred := A.Contains) h
        have l : Covers decode ⟨I.atZero,C.a⟩ (left a) := ⟨ha.1,ma⟩
        have m : Covers decode ⟨J.atZero,C.b⟩ (left b) := ⟨hb.1,mb⟩
        have r : Covers decode ⟨C.a,I.atOne⟩ (right a) := ⟨ma,ha.2⟩
        have n : Covers decode ⟨C.b,J.atOne⟩ (right b) := ⟨mb,hb.2⟩
        have sl := walk_sound s ht hn l m (restrict hq).1 sub.1 hv (d+1)
        have sr := walk_sound s ht hn r n (restrict hq).2 sub.2 hv (d+1)
        exact combine_improves s (sl.1 0 h0) (sr.1 0 h0)
          (ih l m (restrict hq).1 sub.1 hv) (ih r n (restrict hq).2 sub.2 hv)

theorem search_nested (s : Valid decode e) (ht : decode tol = some ε)
    (ha : Covers decode I a) (hb : Covers decode J b)
    {cap : ℕ} {r : Result F} (hr : search e tol I J cap = some r) :
    ∃ t, search e tol I J (cap+1) = some t ∧ Improves decode r t := by
  simp only [search,Bind.bind,Pure.pure] at hr ⊢
  split at hr <;> try contradiction
  rename_i htol
  have hn : 0 ≤ ε := le_of_not_gt fun h => htol ((s.lt _ _ _ _ ht s.zero).mpr h)
  simp only [if_neg htol]
  cases hP : enclose e I J 0 with
  | none => rw [hP] at hr; contradiction
  | some B =>
    rw [hP] at hr
    have h : Within (GradientProduct.range a b) a b := GradientProduct.encloses a b
    have hp : Encloses decode B a b := DirectedGradient.product_sound s ha hb hP
    have hw := initial_sound s ha hb hp h
    cases hcheck : check e tol B (initial e I J B) <;> simp [hcheck] at hr ⊢
    · cases Option.some.inj hr
      exact ⟨_,rfl,walk_nested s ht hn ha hb hp h hw cap⟩
    · cases Option.some.inj hr
      exact ⟨_,rfl,same _ _⟩

/-- The final check cannot change the enclosure. A previously established
accuracy guarantee therefore also holds at every larger cap. -/
theorem nested (s : Valid decode e) (ht : decode tol = some ε)
    (ha : Covers decode I a) (hb : Covers decode J b)
    {cap : ℕ} {r : Result F} (hr : run e tol I J cap = some r) :
    ∃ t, run e tol I J (cap+1) = some t ∧ region decode t.box ⊆ region decode r.box ∧
      (r.certified = true → Accurate decode (GradientProduct.range a b) ε t.box) := by
  have hs := run_sound s ht ha hb hr
  simp only [run,Bind.bind,Pure.pure] at hr ⊢
  cases h : search e tol I J cap with
  | none => rw [h] at hr; contradiction
  | some R =>
    rw [h] at hr
    cases Option.some.inj hr
    obtain ⟨T,hT,imp⟩ := search_nested s ht ha hb h
    rw [hT]
    refine ⟨_,rfl,?_,?_⟩
    · simp only [finish_box]; exact imp.1
    · intro ok
      rw [finish_box]
      have new := search_sound s ht ha hb hT
      apply accurate (r := { T with certified := true }) _ (GradientProduct.exact_range _ _) rfl
      refine ⟨new.1,fun _ => ?_,new.2.2⟩
      have old := hs.2.1 ok
      rw [finish_box] at old
      obtain ⟨l,u,hl,hu,lg,ug⟩ := old
      obtain ⟨i,j,hi,hj,lo,up⟩ := new.1 0 ⟨le_rfl,zero_le_one⟩
      have bound {z : ℝ} (hz : Contains decode T.box z) : l ≤ z ∧ z ≤ u := by
        obtain ⟨x,y,hx,hy,hxy⟩ := imp.1 hz
        cases Option.some.inj (hl.symm.trans hx)
        cases Option.some.inj (hu.symm.trans hy)
        exact hxy
      have low := bound (z := i) ⟨_,_,hi,hj,le_rfl,lo.trans up⟩
      have high := bound (z := j) ⟨_,_,hi,hj,lo.trans up,le_rfl⟩
      exact ⟨_,_,hi,hj,(sub_le_sub_left low.1 _).trans lg,(sub_le_sub high.2 le_rfl).trans ug⟩

end GeneralizedIntervalArithmetic.CertifiedGradient
