import GradientRational
import GradientEdgeWitness

namespace GeneralizedIntervalArithmetic.GradientClip
open GradientRational GradientBox
open GradientZonotope (Vec)
open GradientWitness (Factor)
open IntervalDotProduct (dot)

variable {n : ℕ}
abbrev Point (n : ℕ) := Fin n → ℚ
noncomputable def real (p : Point n) : Vec n := fun i => p i
noncomputable def mix (p q : Vec n) (t : ℝ) : Vec n := fun i => (1-t)*p i + t*q i

/-- Every linear objective can be matched or improved at a listed point. -/
def Supported (ps : List (Point n)) (x : Vec n) : Prop :=
  ∀ w : Vec n, ∃ p ∈ ps, dot w x ≤ dot w (real p)

private theorem gap (L U : Finset ℝ) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    ∃ r : ℝ, (∀ a ∈ L, a < r) ∧ ∀ b ∈ U, r < b := by
  by_cases hl : L.Nonempty
  · obtain ⟨a,ha,ma⟩ := L.exists_max_image id hl
    by_cases hu : U.Nonempty
    · obtain ⟨b,hb,mb⟩ := U.exists_min_image id hu
      obtain ⟨r,hr,hs⟩ := exists_between (h a ha b hb)
      exact ⟨r,fun i hi => lt_of_le_of_lt (ma i hi) hr,fun j hj => hs.trans_le (mb j hj)⟩
    exact ⟨a+1,fun i hi => lt_of_le_of_lt (ma i hi) (lt_add_one a),fun j hj => (hu ⟨j,hj⟩).elim⟩
  by_cases hu : U.Nonempty
  · obtain ⟨b,hb,mb⟩ := U.exists_min_image id hu
    exact ⟨b-1,fun i hi => (hl ⟨i,hi⟩).elim,fun j hj => (sub_one_lt b).trans_le (mb j hj)⟩
  exact ⟨0,fun i hi => (hl ⟨i,hi⟩).elim,fun j hj => (hu ⟨j,hj⟩).elim⟩

variable {ps : List (Point n)} {x : Vec n}

/-- Intersect with a half-space, or with its bounding plane when x is
on it. If neither a retained point nor a crossing segment suffices,
a separating linear objective contradicts support. -/
theorem slice (hx : Supported ps x) (w a : Vec n) (c : ℝ)
    (hf : 0 ≤ dot a x + c) :
    let f := fun p => dot a (real p) + c
    let g := fun p => dot w (real p) - dot w x
    (∃ p ∈ ps, 0 ≤ f p ∧ (dot a x + c = 0 → f p = 0) ∧ 0 ≤ g p) ∨
    (∃ p ∈ ps, ∃ q ∈ ps, 0 < f p ∧ f q < 0 ∧ f q*g p ≤ f p*g q) := by
  classical
  intro f g
  by_contra! h
  let r := fun p => g p / f p
  let L := (ps.toFinset.filter fun p => 0 < f p).image r
  let U := (ps.toFinset.filter fun p => f p < 0).image r
  let B := if dot a x + c = 0 then U else insert 0 U
  have sep : ∀ l ∈ L, ∀ u ∈ B, l < u := by
    intro l hl u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    simp only [Finset.mem_filter,List.mem_toFinset] at hp
    have aux (hu : u ∈ U) : r p < u := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
      simp only [Finset.mem_filter,List.mem_toFinset] at hq
      rw [show r p = _ from rfl,div_lt_iff₀ hp.2,mul_comm,← mul_div_assoc,
          lt_div_iff_of_neg hq.2,mul_comm (g p)]
      exact h.2 p hp.1 q hq.1 hp.2 hq.2
    unfold B at hu
    split at hu
    · exact aux hu
    · rename_i hn
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact div_neg_of_neg_of_pos (h.1 p hp.1 hp.2.le (fun e => (hn e).elim)) hp.2
      exact aux hu
  obtain ⟨s,sl,su⟩ := gap L B sep
  have hs : s*(dot a x+c) ≤ 0 := by
    by_cases h0 : dot a x + c = 0
    · simp [h0]
    exact mul_nonpos_of_nonpos_of_nonneg (su 0 (by simp [B,h0])).le hf
  obtain ⟨p,hp,hw⟩ := hx (fun i => w i - s*a i)
  have eq (y : Vec n) : dot (fun i => w i - s*a i) y = dot w y - s*dot a y := by
    simp [dot,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [eq,eq] at hw
  have bad : g p < s*f p := by
    rcases lt_trichotomy (f p) 0 with hn | hz | ht
    · have hu : r p ∈ U := Finset.mem_image.mpr ⟨p,by simp [hp,hn],rfl⟩
      exact (lt_div_iff_of_neg hn).mp (su (r p) (by unfold B; split <;> simp [hu]))
    · rw [hz,mul_zero]
      exact h.1 p hp hz.ge (fun _ => hz)
    · exact (div_lt_iff₀ ht).mp (sl (r p) (Finset.mem_image.mpr ⟨p,by simp [hp,ht],rfl⟩))
  unfold f g at bad
  linarith

theorem mix_dot (w p q : Vec n) (t : ℝ) :
    dot w (mix p q t) = (1-t)*dot w p + t*dot w q := by
  simp only [dot,mix,mul_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (w _) (1-t),mul_left_comm (w _) t,← Finset.mul_sum]

theorem mix_val (a : Factor n) (p q : Vec n) (t : ℝ) :
    val a (mix p q t) = (1-t)*val a p + t*val a q := by
  simp only [val,LinearModelInference.predict,mix_dot]
  ring

theorem cross (u v : ℝ) (hu : 0 < u) (hv : v < 0) :
    let t := u/(u-v)
    t ∈ Set.Icc (0:ℝ) 1 ∧ (1-t)*u+t*v = 0 ∧
    ∀ a b : ℝ, v*a ≤ u*b → 0 ≤ (1-t)*a+t*b := by
  have hs : 0 < u-v := by linarith
  dsimp only
  refine ⟨⟨(div_pos hu hs).le,(div_le_one hs).mpr (by linarith)⟩,?_,?_⟩
  · field_simp; ring
  intro a b h
  rw [show (1-u/(u-v))*a+u/(u-v)*b = (u*b-v*a)/(u-v) by field_simp; ring]
  exact div_nonneg (sub_nonneg.mpr h) hs.le

def eval (a : Factor n) (p : Point n) : ℚ :=
  (∑ i, ((a.change[i] : Int) : ℚ)*p i) + a.base

theorem eval_eq (a : Factor n) (p : Point n) : (eval a p : ℝ) = val a (real p) := by
  simp [eval,val,real,LinearModelInference.predict,dot,GradientRational.slope]

def cut (a : Factor n) (p q : Point n) : Point n :=
  let t := eval a p / (eval a p - eval a q)
  fun i => (1-t)*p i + t*q i

theorem cut_eq (a : Factor n) (p q : Point n) :
    real (cut a p q) = mix (real p) (real q)
      (val a (real p)/(val a (real p)-val a (real q))) := by
  ext i
  simp only [real,cut,mix,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_div,eval_eq]

/-- Store each new intersection once. A point is a function, so
retaining nested cuts can otherwise replay the entire chain of
interpolations on each coordinate access in descendant regions. -/
def materialize (ps : List (Point n)) : List (Point n) :=
  let vs := ps.map fun p => Vector.ofFn p
  vs.map fun v i => v[i]

theorem materialize_eq (ps : List (Point n)) : materialize ps = ps := by
  have h (p : Point n) : (fun i : Fin n => (Vector.ofFn p)[i]) = p :=
    funext fun i => Vector.getElem_ofFn i.isLt
  simp [materialize,List.map_map,Function.comp_def,h]

/-- Clip to the positive side. Reject a branch supported only on the
plane. All opposite pairs are safe, even if they are diagonals. -/
def clip (a : Factor n) (ps : List (Point n)) : List (Point n) :=
  let pos := ps.filter fun p => decide (0 < eval a p)
  let neg := ps.filter fun p => decide (eval a p < 0)
  if pos.isEmpty then [] else
    (ps.filter fun p => decide (0 ≤ eval a p)) ++
      materialize (pos.flatMap fun p => neg.map (cut a p))

theorem mem_clip {a : Factor n} {r : Point n} :
    r ∈ clip a ps ↔ (∃ p ∈ ps, 0 < val a (real p)) ∧
      ((r ∈ ps ∧ 0 ≤ val a (real r)) ∨
        ∃ p ∈ ps, 0 < val a (real p) ∧ ∃ q ∈ ps, val a (real q) < 0 ∧ cut a p q = r) := by
  have pos (p : Point n) : 0 < eval a p ↔ 0 < val a (real p) := by
    rw [← eval_eq,Rat.cast_pos]
  have neg (p : Point n) : eval a p < 0 ↔ val a (real p) < 0 := by
    rw [← eval_eq,Rat.cast_lt_zero]
  have nn (p : Point n) : 0 ≤ eval a p ↔ 0 ≤ val a (real p) := by
    rw [← eval_eq,Rat.cast_nonneg]
  simp only [clip,materialize_eq]
  split
  · rename_i h
    simp only [List.isEmpty_iff] at h
    have no : ¬∃ p ∈ ps, 0 < val a (real p) := by
      rintro ⟨p,hp,he⟩
      have hh : p ∈ ps.filter (fun p => decide (0 < eval a p)) := List.mem_filter.mpr ⟨hp,decide_eq_true ((pos p).mpr he)⟩
      rw [h] at hh
      contradiction
    simp [no]
  rename_i h
  have yes : ∃ p ∈ ps, 0 < val a (real p) := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr h)
    simp only [List.mem_filter,decide_eq_true_eq,pos] at hp
    exact ⟨p,hp⟩
  simp only [yes,true_and,List.mem_append,List.mem_filter,List.mem_flatMap,
    List.mem_map,decide_eq_true_eq,pos,neg,nn,and_assoc]

theorem clip_support (hx : Supported ps x) (a : Factor n) (hp : 0 < val a x) :
    Supported (clip a ps) x := by
  have yes : ∃ p ∈ ps, 0 < val a (real p) := by
    obtain ⟨p,hp',h⟩ := hx (slope a)
    exact ⟨p,hp',hp.trans_le (add_le_add h (le_refl (a.base:ℝ)))⟩
  intro w
  rcases slice hx w (slope a) a.base hp.le with ⟨p,hp',h,_,hg⟩ | ⟨p,hp',q,hq',u,v,hg⟩
  · exact ⟨p,mem_clip.mpr ⟨yes,.inl ⟨hp',h⟩⟩,sub_nonneg.mp hg⟩
  refine ⟨cut a p q,mem_clip.mpr ⟨yes,.inr ⟨p,hp',u,q,hq',v,rfl⟩⟩,?_⟩
  rw [cut_eq,mix_dot]
  have hn := (cross (val a (real p)) (val a (real q)) u v).2.2 _ _ hg
  linarith

variable {I : Box Int n} {fs : List (Factor n)}

/-- Verify a proposed segment in every coordinate. A failed proposal
keeps all points, including in higher dimensional cuts. -/
def between (i : Fin n) (p q r : Point n) : Bool :=
  let t := (r i-p i)/(q i-p i)
  decide (0 ≤ t ∧ t ≤ 1 ∧ ∀ j, r j = (1-t)*p j + t*q j)

private def endpoints {A : Type} [DecidableEq A] (ps : List A) (p : A) (rs : List A)
    (score : A → ℚ) (check : A → A → A → Bool) : List A :=
  let ends := rs.foldl (fun (e : A × A) b =>
    (if score e.1 ≤ score b then e.1 else b, if score b ≤ score e.2 then e.2 else b)) (p,p)
  if ends.1 ∈ ps ∧ ends.2 ∈ ps ∧ ps.all (check ends.1 ends.2)
  then [ends.1,ends.2] else ps

def shorten (ps : List (Point n)) : List (Point n) :=
  match ps with
  | [] => []
  | p::rs =>
    match (List.finRange n).find? (fun i => rs.any fun q => decide (q i ≠ p i)) with
    | none => ps
    | some i => endpoints ps p rs (fun q => q i) (between i)

private theorem shorten_spec (ps : List (Point n)) :
    shorten ps ⊆ ps ∧ ∀ p ∈ ps, Supported (shorten ps) (real p) := by
  have keep : ps ⊆ ps ∧ ∀ p ∈ ps, Supported ps (real p) :=
    ⟨fun _ h => h,fun p hp _ => ⟨p,hp,le_rfl⟩⟩
  have use (i : Fin n) (l u : Point n) (h : l ∈ ps ∧ u ∈ ps ∧ ps.all (between i l u)) :
      [l,u] ⊆ ps ∧ ∀ p ∈ ps, Supported [l,u] (real p) := by
    refine ⟨by simp [h.1,h.2.1],?_⟩
    intro p hp w
    let t := (p i-l i)/(u i-l i)
    have ht : 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, p j = (1-t)*l j + t*u j :=
      of_decide_eq_true (List.all_eq_true.mp h.2.2 p hp)
    have e : real p = mix (real l) (real u) t := by
      ext j
      simp only [real,mix,ht.2.2 j,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    have hl : (0:ℝ) ≤ t := by exact_mod_cast ht.1
    have hu : (t:ℝ) ≤ 1 := by exact_mod_cast ht.2.1
    rw [e,mix_dot]
    rcases le_total (dot w (real l)) (dot w (real u)) with a | a
    · exact ⟨u,by simp,by nlinarith⟩
    exact ⟨l,by simp,by nlinarith⟩
  cases ps with
  | nil => exact keep
  | cons p rs =>
    unfold shorten
    dsimp only
    split
    · exact keep
    unfold endpoints
    dsimp only
    split
    · exact use _ _ _ (by assumption)
    exact keep

def trim (a : Factor n) (ps : List (Point n)) : List (Point n) :=
  ps.filter (fun p => decide (eval a p ≠ 0)) ++
    shorten (ps.filter (fun p => decide (eval a p = 0)))

private theorem trim_sub (a : Factor n) : trim a ps ⊆ ps := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact (List.mem_filter.mp h).1
  exact (List.mem_filter.mp ((shorten_spec _).1 h)).1

theorem trim_support (a : Factor n) (hx : Supported ps x) : Supported (trim a ps) x := by
  intro w
  obtain ⟨p,hp,h⟩ := hx w
  by_cases hz : eval a p = 0
  · obtain ⟨q,hq,h'⟩ := (shorten_spec (ps.filter (fun p => decide (eval a p = 0)))).2
      p (by simp [hp,hz]) w
    exact ⟨q,List.mem_append.mpr (.inr hq),h.trans h'⟩
  exact ⟨p,List.mem_append.mpr (.inl (by simp [hp,hz])),h⟩

/-- Keep only regions with a strict positive witness. If the other
side is absent, the closed geometry survives unchanged, including
any points on the plane. Only a genuine crossing needs intersections. -/
def advance (a : Factor n) (ps : List (Point n)) : List (Point n) :=
  if ps.any (fun p => decide (0 < eval a p)) then
    if ps.any (fun p => decide (eval a p < 0)) then trim a (clip a ps).dedup
    else ps
  else []

theorem advance_sub (a : Factor n) : advance a ps ⊆ clip a ps := by
  intro p hp
  unfold advance at hp
  split at hp
  · rename_i yes
    split at hp
    · exact List.mem_dedup.mp (trim_sub a hp)
    rename_i no
    simp only [List.any_eq_true,decide_eq_true_eq] at yes no
    obtain ⟨q,hq,h⟩ := yes
    apply mem_clip.mpr
    exact ⟨⟨q,hq,by rw [← eval_eq,Rat.cast_pos]; exact h⟩,
      .inl ⟨hp,by rw [← eval_eq,Rat.cast_nonneg]; exact le_of_not_gt (fun r => no ⟨p,hp,r⟩)⟩⟩
  contradiction

theorem advance_support (hx : Supported ps x) (a : Factor n) (hp : 0 < val a x) :
    Supported (advance a ps) x := by
  have h := clip_support hx a hp
  obtain ⟨p,hp',_⟩ := h (slope a)
  obtain ⟨q,hq,he⟩ := (mem_clip.mp hp').1
  rw [← eval_eq,Rat.cast_pos] at he
  unfold advance
  rw [if_pos (List.any_eq_true.mpr ⟨q,hq,decide_eq_true he⟩)]
  split
  · apply trim_support
    simpa only [Supported,List.mem_dedup] using h
  exact hx

def corners (I : Box Int n) : List (Point n) :=
  (GradientEdge.sides n).map fun s i => if s i then (I i).hi else (I i).lo

def points (I : Box Int n) : List (Factor n) → List (Point n)
  | [] => (corners I).dedup
  | a::as => advance a (points I as)

def region (I : Box Int n) (fs : List (Factor n)) : Set (Vec n) :=
  {x | x ∈ Set.Icc (low I) (high I) ∧ ∀ a ∈ fs, 0 < val a x}

def relaxed (I : Box Int n) (fs : List (Factor n)) : Set (Vec n) :=
  {x | x ∈ Set.Icc (low I) (high I) ∧ ∀ a ∈ fs, 0 ≤ val a x}

theorem support (hx : x ∈ region I fs) : Supported (points I fs) x := by
  induction fs with
  | nil =>
    intro w
    let s := fun i => decide (0 < w i)
    refine ⟨_,List.mem_dedup.mpr (List.mem_map.mpr ⟨s,GradientEdge.all_sides s,rfl⟩),?_⟩
    apply Finset.sum_le_sum
    intro i _
    simp only [real,s,decide_eq_true_eq]
    split
    · simp only [Rat.cast_intCast]
      exact mul_le_mul_of_nonneg_left (hx.1.2 i) (le_of_lt (by assumption))
    simp only [Rat.cast_intCast]
    exact mul_le_mul_of_nonpos_left (hx.1.1 i) (le_of_not_gt (by assumption))
  | cons a as ih =>
    exact advance_support (ih ⟨hx.1,fun f hf => hx.2 f (List.mem_cons_of_mem a hf)⟩)
      a (hx.2 a List.mem_cons_self)

theorem mix_relaxed {y : Vec n} (hx : x ∈ relaxed I fs) (hy : y ∈ relaxed I fs)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : mix x y t ∈ relaxed I fs := by
  have h := sub_nonneg.mpr ht.2
  refine ⟨convex_Icc (𝕜 := ℝ) _ _ hx.1 hy.1 h ht.1 (sub_add_cancel _ _),?_⟩
  intro a ha
  rw [mix_val]
  exact add_nonneg (mul_nonneg h (hx.2 a ha)) (mul_nonneg ht.1 (hy.2 a ha))

/-- A single strictly feasible point makes every relaxed point
approachable from this same sign pattern, even on a degenerate box. -/
theorem approachable (hs : (region I fs).Nonempty) (hx : x ∈ relaxed I fs) :
    x ∈ closure (region I fs) := by
  obtain ⟨y,hy⟩ := hs
  have hc : Continuous (mix x y) := by unfold mix; fun_prop
  have hz : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by rw [closure_Ioc zero_ne_one]; simp
  have sub : mix x y '' Set.Ioc (0:ℝ) 1 ⊆ region I fs := by
    rintro _ ⟨t,ht,rfl⟩
    have h := sub_nonneg.mpr ht.2
    refine ⟨convex_Icc (𝕜 := ℝ) _ _ hx.1 hy.1 h ht.1.le (sub_add_cancel _ _),?_⟩
    intro a ha
    rw [mix_val]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h (hx.2 a ha)) (mul_pos ht.1 (hy.2 a ha))
  simpa only [show mix x y 0 = x by ext i; simp [mix]] using closure_mono sub (mem_closure_image hc.continuousAt hz)

theorem points_valid (hi : low I ≤ high I) {p : Point n} (hp : p ∈ points I fs) :
    real p ∈ relaxed I fs ∧ (region I fs).Nonempty := by
  induction fs generalizing p with
  | nil =>
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hp)
    refine ⟨⟨?_,by simp⟩,low I,⟨le_rfl,hi⟩,by simp⟩
    constructor <;> intro i <;> simp only [real] <;> split <;> simp only [Rat.cast_intCast] <;>
      first | exact hi i | exact le_rfl
  | cons a as ih =>
    obtain ⟨⟨r,hr,hr'⟩,h⟩ := mem_clip.mp (advance_sub a hp)
    obtain ⟨hv,hs⟩ := ih hr
    have hc : Continuous (val a) := by unfold val LinearModelInference.predict dot; fun_prop
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (approachable hs hv) _
      (isOpen_lt continuous_const hc) hr'
    have pair : real p ∈ relaxed I as ∧ 0 ≤ val a (real p) := by
      rcases h with ⟨hp',h⟩ | ⟨u,hu,h1,v,hv,h2,rfl⟩
      · exact ⟨(ih hp').1,h⟩
      have hh := cross _ _ h1 h2
      rw [cut_eq,mix_val]
      exact ⟨mix_relaxed (ih hu).1 (ih hv).1 hh.1,hh.2.1.ge⟩
    refine ⟨⟨pair.1.1,?_⟩,y,hy'.1,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pair.2
      exact pair.1.2 _ hf
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hy
    exact hy'.2 _ hf

/-- Slice through x at fixed second factor. On this plane the product
is linear up to a constant, so a segment suffices in either direction. -/
theorem segment_support (hx : Supported ps x) (a b : Factor n) (s : ℝ) :
    ∃ p ∈ ps, ∃ q ∈ ps, ∃ t ∈ Set.Icc (0:ℝ) 1,
      let y := mix (real p) (real q) t
      s*(val a x*val b x) ≤ s*(val a y*val b y) := by
  let w := fun i => (s*val b x)*slope a i
  let f := fun y => dot (slope b) y + -dot (slope b) x
  have hz : f x = 0 := add_neg_cancel _
  have bound (y : Vec n) (he : f y = 0) (hg : dot w x ≤ dot w y) :
      s*(val a x*val b x) ≤ s*(val a y*val b y) := by
    have hb : val b y = val b x := by
      unfold val LinearModelInference.predict
      rw [show dot (slope b) y = dot (slope b) x from sub_eq_zero.mp he]
    have eq (z : Vec n) : dot w z = s*val b x * (val a z - a.base) := by
      simp [dot,w,val,LinearModelInference.predict,Finset.mul_sum,mul_assoc]
    rw [eq,eq] at hg
    rw [hb]
    linarith
  rcases slice hx w (slope b) (-dot (slope b) x) hz.ge with
    ⟨p,hp,_,he,hg⟩ | ⟨p,hp,q,hq,u,v,hg⟩
  · refine ⟨p,hp,p,hp,0,by simp,?_⟩
    dsimp only
    rw [show mix (real p) (real p) 0 = real p by ext i; simp [mix]]
    exact bound _ (he hz) (sub_nonneg.mp hg)
  let t := f (real p)/(f (real p)-f (real q))
  obtain ⟨ht,he,hs⟩ := cross (f (real p)) (f (real q)) u v
  refine ⟨p,hp,q,hq,t,ht,bound _ ?_ ?_⟩
  · unfold f
    rw [mix_dot]
    change (1-t)*f (real p)+t*f (real q) = 0 at he
    unfold f at he
    linarith
  rw [mix_dot]
  have h : 0 ≤ (1-t)*(dot w (real p)-dot w x)+t*(dot w (real q)-dot w x) := hs _ _ hg
  linarith

def along (a : Factor n) (p q : Point n) : QAffine := ⟨eval a p,eval a q⟩

def extrema (ps : List (Point n)) (a b : Factor n) : List ℚ :=
  ps.flatMap fun p => ps.flatMap fun q =>
    let r := GradientProduct.range (along a p q) (along b p q)
    [r.lo,r.hi]

private theorem segment_exact (a b : Factor n) (p q : Point n) :
    GradientWidth.Exact (Set.Icc (0:ℝ) 1)
      (fun t => val a (mix (real p) (real q) t) * val b (mix (real p) (real q) t))
      (GradientProduct.range (along a p q) (along b p q)) := by
  have eq : GradientProduct.value (along a p q) (along b p q) =
      fun t => val a (mix (real p) (real q) t) * val b (mix (real p) (real q) t) := by
    ext t
    simp only [GradientProduct.value,along,QAffine.value,eval_eq,mix_val]
  rw [← eq]
  exact GradientProduct.exact_range _ _

/-- If a product vanishes everywhere, both extrema of every tested
segment are zero, including segments between coincident points. -/
theorem extrema_zero {a b : Factor n} (h : ∀ x, val a x * val b x = 0)
    {z : ℚ} (hz : z ∈ extrema ps a b) : z = 0 := by
  obtain ⟨p,_,h₁⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,_,h₂⟩ := List.mem_flatMap.mp h₁
  have e := segment_exact a b p q
  obtain ⟨_,_,hl⟩ := e.lower
  obtain ⟨_,_,hu⟩ := e.upper
  rcases List.mem_cons.mp h₂ with rfl | h₂
  · exact Rat.cast_injective (hl.symm.trans ((h _).trans Rat.cast_zero.symm))
  cases List.mem_singleton.mp h₂
  exact Rat.cast_injective (hu.symm.trans ((h _).trans Rat.cast_zero.symm))

theorem extrema_cover (hx : x ∈ region I fs) (a b : Factor n) :
    ∃ l ∈ extrema (points I fs) a b, ∃ u ∈ extrema (points I fs) a b,
      (l:ℝ) ≤ val a x * val b x ∧ val a x * val b x ≤ u := by
  obtain ⟨p,hp,q,hq,t,ht,hl⟩ := segment_support (support hx) a b (-1)
  obtain ⟨r,hr,s,hs,v,hv,hu⟩ := segment_support (support hx) a b 1
  simp only [neg_one_mul,neg_le_neg_iff,one_mul] at hl hu
  refine ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_self⟩⟩,
    _,List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨s,hs,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩,
    ((segment_exact a b p q).encloses t ht).1.trans hl,
    hu.trans ((segment_exact a b r s).encloses v hv).2⟩

theorem extrema_limit (hi : low I ≤ high I) {a b : Factor n} {z : ℚ}
    (hz : z ∈ extrema (points I fs) a b) :
    (z:ℝ) ∈ closure ((fun x => val a x * val b x) '' region I fs) := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  obtain ⟨vp,hs⟩ := points_valid hi hp
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1,
      val a (mix (real p) (real q) t) * val b (mix (real p) (real q) t) = z := by
    rcases List.mem_cons.mp h with rfl | h
    · exact (segment_exact a b p q).lower
    cases List.mem_singleton.mp h
    exact (segment_exact a b p q).upper
  rw [← he]
  have hc : Continuous (fun x => val a x * val b x) := by
    unfold val LinearModelInference.predict dot
    fun_prop
  exact mem_closure_image hc.continuousAt
    (approachable hs (mix_relaxed vp (points_valid hi hq).1 ht))

end GeneralizedIntervalArithmetic.GradientClip
