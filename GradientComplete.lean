import GradientRational

namespace GeneralizedIntervalArithmetic.GradientRational
open HardwareAddition GradientBox GradientInterior
open GradientLine (Coord)
open GradientOptimal (scale scale_pos Tightest decode model Represents)
open GradientZonotope (Vec)
open GradientWitness (Factor Segment)
open Binary64 (Word)

section Rounding
open Binary64Key

private theorem last_spec (p : Nat → Bool) {l h : Nat} (fuel : Nat) (lh : l ≤ h)
    (len : h-l < 2^fuel) (start : p l = true)
    (mono : ∀ i j, l ≤ i → i ≤ j → j ≤ h → p j = true → p i = true) :
    let k := lastTrue p fuel l h
    l ≤ k ∧ k ≤ h ∧ p k = true ∧ ∀ i, l ≤ i → i ≤ h → p i = true → i ≤ k := by
  induction fuel generalizing l h with
  | zero =>
    rw [pow_zero] at len
    simp only [lastTrue]
    exact ⟨le_rfl,lh,start,by intros; omega⟩
  | succ fuel ih =>
    rw [pow_succ] at len
    rw [lastTrue]
    split
    · subst h
      exact ⟨le_rfl,le_rfl,start,fun _ _ h _ => h⟩
    let m := (l+h+1)/2
    have h₁ : l < m := by unfold m; omega
    have h₂ : m ≤ h := by unfold m; omega
    by_cases hm : p m = true
    · rw [if_pos hm]
      obtain ⟨a,b,c,d⟩ := ih (l := m) h₂ (by unfold m; omega) hm
        (fun i j hi => mono i j (h₁.le.trans hi))
      refine ⟨h₁.le.trans a,b,c,fun i _ hi hp => ?_⟩
      exact (le_total i m).elim (fun h => h.trans a) (fun h => d i h hi hp)
    · rw [if_neg hm]
      obtain ⟨a,b,c,d⟩ := ih (h := m-1) (by omega) (by unfold m; omega) start
        (fun i j hi hij hj => mono i j hi hij (by omega))
      refine ⟨a,by exact b.trans (by omega : m-1 ≤ h),c,fun i hi hj hp => d i hi ?_ hp⟩
      have : ¬m ≤ i := fun h => hm (mono m i h₁.le h hj hp)
      omega

def InKeys (i : Nat) := firstKey ≤ i ∧ i ≤ lastKey

private theorem key_ok {w : Word} {v : ℝ} (hv : Binary64.real w = some v) :
    InKeys (key w) := by
  obtain ⟨q,hq,_⟩ := GradientOptimal.unpack hv
  have h := (GradientOptimal.key_range w).mp ((finite_iff w).mpr ⟨q,hq⟩)
  unfold signBit at h
  unfold InKeys firstKey lastKey
  omega

private theorem key_word (lower neg : Bool) {i : Nat} (hi : InKeys i) :
    key (wordAt lower neg i) = (if lower then i else 2^64-i) ∧
      ∃ v, Binary64.real (wordAt lower neg i) = some v := by
  unfold InKeys firstKey lastKey at hi
  have hk (a : Nat) (ha : a < 2^64) :
      key a = if a < 2^63 then 2^63 + a else 2^64 - a := by
    unfold key magnitude signBit
    split <;> omega
  have hw : wordAt lower neg i < 2^64 := by
    simp only [wordAt,Binary64.Word]
    split_ifs <;> omega
  have h : key (wordAt lower neg i) = (if lower then i else 2^64-i) := by
    rw [hk _ hw]
    simp only [wordAt,Binary64.Word]
    split_ifs <;> omega
  refine ⟨h,?_⟩
  have hf : finite (wordAt lower neg i) = true := by
    rw [GradientOptimal.key_range,h]
    unfold signBit
    exact ⟨hw,by split <;> omega⟩
  obtain ⟨q,hq⟩ := (finite_iff _).mp hf
  exact ⟨q,by simp [Binary64.real,hq]⟩

private def rank (lower : Bool) (w : Word) : Nat :=
  if lower then key w else 2^64-key w

private theorem rank_ok (lower : Bool) {w : Word} {v : ℝ} (hv : Binary64.real w = some v) :
    InKeys (rank lower w) := by
  have h := key_ok hv
  unfold InKeys firstKey lastKey at *
  unfold rank
  split <;> omega

private theorem rank_word (lower neg : Bool) {i : Nat} (hi : InKeys i) :
    rank lower (wordAt lower neg i) = i := by
  unfold rank
  rw [(key_word lower neg hi).1]
  unfold InKeys firstKey lastKey at hi
  split <;> omega

private def before (lower : Bool) (x y : ℝ) := if lower then x ≤ y else y ≤ x

private theorem rank_le (lower : Bool) {w z : Word} {a b : ℝ}
    (hw : Binary64.real w = some a) (hz : Binary64.real z = some b) :
    rank lower w ≤ rank lower z ↔ before lower a b := by
  have h := key_ok hw
  have g := key_ok hz
  unfold InKeys lastKey at h g
  cases lower
  · change 2^64-key w ≤ 2^64-key z ↔ b ≤ a
    rw [← GradientOptimal.order hz hw]
    omega
  · exact GradientOptimal.order hw hz

private theorem trans_before {d : Bool} {a b c : ℝ} (h : before d a b) (g : before d b c) :
    before d a c := by
  cases d
  · exact le_trans g h
  · exact le_trans h g

private theorem good_iff {d : Bool} {w : Word} {num D : Int} {v x : ℝ}
    (hw : Binary64.real w = some v) (hd : 0 < (D:ℝ)) (he : (num:ℝ) = x*scale*D) :
    outward d num D w = true ↔ before d v x := by
  obtain ⟨k,hk,h⟩ := GradientOptimal.shifted_exact hw
  have h₁ : k*D ≤ num ↔ v ≤ x := by
    rw [← Int.cast_le (R := ℝ),Int.cast_mul,h,he,mul_le_mul_right hd,mul_le_mul_right scale_pos]
  have h₂ : num ≤ k*D ↔ x ≤ v := by
    rw [← Int.cast_le (R := ℝ),Int.cast_mul,h,he,mul_le_mul_right hd,mul_le_mul_right scale_pos]
  cases d <;> simp [outward,hk,before,h₁,h₂]

private def Best (d : Bool) (v : ℝ) (w : Word) : Prop :=
  ∃ a, Binary64.real w = some a ∧ before d a v ∧
    ∀ z b, Binary64.real z = some b → before d b v → before d b a

private theorem search_best (d neg : Bool) {num D : Int} {v : ℝ}
    (hd : 0 < (D:ℝ)) (he : (num:ℝ) = v*scale*D)
    (fit : ∃ z b, Binary64.real z = some b ∧ before d b v) :
    Best d v (wordAt d neg (lastTrue (fun i => outward d num D (wordAt d neg i))
      64 firstKey lastKey)) := by
  let p := fun i => outward d num D (wordAt d neg i)
  have limit : firstKey ≤ lastKey := by decide
  have lift (i) (hi : InKeys i) {z b} (hz : Binary64.real z = some b)
      (hr : i ≤ rank d z) (hb : before d b v) : p i = true := by
    obtain ⟨a,ha⟩ := (key_word d neg hi).2
    apply (good_iff ha hd he).mpr
    apply trans_before _ hb
    rw [← rank_le d ha hz,rank_word d neg hi]
    exact hr
  have start : p firstKey = true := by
    obtain ⟨z,b,hz,hb⟩ := fit
    exact lift _ ⟨le_rfl,limit⟩ hz (rank_ok d hz).1 hb
  have mono (i j) (hl : firstKey ≤ i) (h : i ≤ j) (hu : j ≤ lastKey) (hj : p j = true) :
      p i = true := by
    have hje : InKeys j := ⟨hl.trans h,hu⟩
    obtain ⟨b,hb⟩ := (key_word d neg hje).2
    exact lift i ⟨hl,h.trans hu⟩ hb (by rwa [rank_word d neg hje]) ((good_iff hb hd he).mp hj)
  let k := lastTrue p 64 firstKey lastKey
  obtain ⟨hl,hu,hk,hmax⟩ := last_spec p 64 limit (by decide) start mono
  have hi : InKeys k := ⟨hl,hu⟩
  obtain ⟨a,ha⟩ := (key_word d neg hi).2
  refine ⟨a,ha,(good_iff ha hd he).mp hk,?_⟩
  intro z b hz hb
  have hj := rank_ok d hz
  apply (rank_le d hz ha).mp
  rw [rank_word d neg hi]
  exact hmax _ hj.1 hj.2 (lift _ hj hz le_rfl hb)

private theorem fast_best {d : Bool} {num D : Int} {v : ℝ} {w : Word}
    (hd : 0 < (D:ℝ)) (he : (num:ℝ) = v*scale*D)
    (ok : (outward d num D w && GradientOptimal.excludes d w num D) = true) :
    Best d v w := by
  obtain ⟨h,hx⟩ := Bool.and_eq_true _ _ |>.mp ok
  have someUnits : ∃ k, shiftedUnits w = some k := by
    cases hs : shiftedUnits w with
    | none => simp [outward,hs] at h
    | some k => exact ⟨k,rfl⟩
  obtain ⟨_,hs⟩ := someUnits
  obtain ⟨a,ha,_⟩ := GradientOptimal.decodes hs
  refine ⟨a,ha,(good_iff ha hd he).mp h,fun z b hz => ?_⟩
  have hh := GradientOptimal.excludes_sound ha hz hd he hx
  cases d <;> exact hh

private theorem propose_best (d : Bool) {z : Ratio} {v : ℝ}
    (hz : 0 < z.den) (hv : z.value = v*(scale:ℝ)^7)
    (fit : ∃ w a, Binary64.real w = some a ∧ before d a v) :
    ∃ w, propose d z = some w ∧ Best d v w := by
  have pos : 0 < (z.den:ℝ) := by exact_mod_cast hz
  let D := z.den*scale^6
  have hd : 0 < (D:ℝ) := by
    simp only [D,Int.cast_mul,Int.cast_pow]
    exact mul_pos pos (pow_pos scale_pos _)
  have he : (z.num:ℝ) = v*scale*D := by
    rw [(div_eq_iff pos.ne').mp hv]
    simp only [D,Int.cast_mul,Int.cast_pow]
    ring
  have fallback := search_best d (decide (z.num < 0)) hd he fit
  simp only [propose]
  split
  · exact ⟨_,rfl,fallback⟩
  split
  · exact ⟨_,rfl,fast_best hd he ‹_›⟩
  · exact ⟨_,rfl,fallback⟩

end Rounding

section Attainment

variable {n h k : ℕ} {I : Box Int n} {a b : Factor n}

/-- Every listed ratio is a genuine value, including the interpolated
stationary point. This is the reverse direction needed for completeness. -/
private theorem values_attained {a b c d : Int} {z : Ratio} (hz : z ∈ values a b c d) :
    0 < z.den ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
      z.value = ((1-t)*a+t*c)*((1-t)*b+t*d) := by
  have ends (h : z ∈ [⟨a*b,1⟩,⟨c*d,1⟩]) :
      0 < z.den ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
        z.value = ((1-t)*a+t*c)*((1-t)*b+t*d) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by exact one_pos,0,by norm_num,by simp [Ratio.value]⟩
    · exact ⟨by exact one_pos,1,by norm_num,by simp [Ratio.value]⟩
  have interior (r s : Int) (hr : 0 < r ∧ r < s)
      (h : z = ⟨(a*s+r*(c-a))*(b*s+r*(d-b)),s*s⟩) :
      0 < z.den ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
        z.value = ((1-t)*a+t*c)*((1-t)*b+t*d) := by
    subst z
    have hs := hr.1.trans hr.2
    have hp : 0 < (s:ℝ) := by exact_mod_cast hs
    refine ⟨mul_pos hs hs,(r:ℝ)/s,⟨div_nonneg (by exact_mod_cast hr.1.le) hp.le,?_⟩,?_⟩
    · rw [div_le_iff₀ hp,one_mul]
      exact_mod_cast hr.2.le
    · simp only [Ratio.value,Int.cast_mul,Int.cast_add,Int.cast_sub]
      field_simp
      ring
  simp only [values] at hz
  split_ifs at hz <;> first | exact ends hz | exact (List.mem_cons.mp hz).elim (interior _ _ ‹_›) ends

private theorem segment_attained (hi : low I ≤ high I) (s : Segment n) {z : Ratio}
    (hz : z ∈ onSegment I a b s) :
    0 < z.den ∧ ∃ x ∈ Set.Icc (low I) (high I), z.value = val a x * val b x := by
  obtain ⟨hd,t,ht,he⟩ := values_attained hz
  let L := fun j : Fin n => if s.left[j] then high I j else low I j
  let H := fun j : Fin n => if s.right[j] then high I j else low I j
  let x := fun j => (1-t)*L j+t*H j
  have mix (f : Factor n) : val f x = (1-t)*val f L+t*val f H := by
    simp only [val,x,LinearModelInference.predict,IntervalDotProduct.dot,mul_add,Finset.sum_add_distrib]
    simp_rw [mul_left_comm (slope f _) (1-t),mul_left_comm (slope f _) t,← Finset.mul_sum]
    ring
  have mem (j) : low I j ≤ x j ∧ x j ≤ high I j := by
    have hl : low I j ≤ L j ∧ L j ≤ high I j := by unfold L; split <;> simp [hi j]
    have hh : low I j ≤ H j ∧ H j ≤ high I j := by unfold H; split <;> simp [hi j]
    have hp := sub_nonneg.mpr ht.2
    unfold x
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hl.1 hp,mul_le_mul_of_nonneg_left hh.1 ht.1]
    · nlinarith [mul_le_mul_of_nonneg_left hl.2 hp,mul_le_mul_of_nonneg_left hh.2 ht.1]
  refine ⟨hd,x,⟨fun j => (mem j).1,fun j => (mem j).2⟩,?_⟩
  simp only [corner_val] at he
  rw [mix,mix]
  exact he

theorem sweep_attained (hi : low I ≤ high I) {z : Ratio} (hz : z ∈ sweep I a b) :
    0 < z.den ∧ ∃ x ∈ Set.Icc (low I) (high I), z.value = val a x * val b x := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hz
  rcases List.mem_append.mp h with h | h <;> exact segment_attained hi _ h

end Attainment

section Selection

private theorem choose_spec (d : Bool) {a b : Ratio} (ha : 0 < a.den) (hb : 0 < b.den) :
    (choose d a b = a ∨ choose d a b = b) ∧
    before d (choose d a b).value a.value ∧ before d (choose d a b).value b.value := by
  have p : 0 < (a.den:ℝ) := by exact_mod_cast ha
  have q : 0 < (b.den:ℝ) := by exact_mod_cast hb
  have ab : a.num*b.den ≤ b.num*a.den ↔ a.value ≤ b.value := by
    rw [Ratio.value,Ratio.value,div_le_div_iff₀ p q]
    exact_mod_cast Iff.rfl
  have ba : b.num*a.den ≤ a.num*b.den ↔ b.value ≤ a.value := by
    rw [Ratio.value,Ratio.value,div_le_div_iff₀ q p]
    exact_mod_cast Iff.rfl
  cases d <;> simp only [choose,before,Bool.false_eq_true,↓reduceIte,ab,ba] <;>
    split <;> simp_all only [le_refl,or_true,true_or,true_and,and_true] <;> linarith

private theorem select_spec (d : Bool) (xs : List Ratio) (a : Ratio)
    (hp : ∀ z ∈ a::xs, 0 < z.den) :
    let b := xs.foldl (choose d) a
    b ∈ a::xs ∧ ∀ z ∈ a::xs, before d b.value z.value := by
  induction xs generalizing a with
  | nil => cases d <;> simp [before]
  | cons y ys ih =>
    have ha := hp a (by simp)
    have hy := hp y (by simp)
    obtain ⟨hc,hl,hr⟩ := choose_spec d ha hy
    have sub : ∀ z ∈ choose d a y :: ys, z ∈ a::y::ys := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · rcases hc with eq | eq <;> simp [eq]
      · simp [h]
    obtain ⟨mem,best⟩ := ih _ (fun z h => hp z (sub z h))
    refine ⟨sub _ mem,?_⟩
    intro z hz
    have h := best _ List.mem_cons_self
    rcases List.mem_cons.mp hz with rfl | hz
    · exact trans_before h hl
    rcases List.mem_cons.mp hz with rfl | hz
    · exact trans_before h hr
    exact best z (List.mem_cons_of_mem _ hz)

/-- A finite enclosure exists. This includes all real values between
the two finite extremes, whether or not they are binary64 numbers. -/
def Fits (V : Set ℝ) : Prop :=
  ∃ i j l u, Binary64.real i = some l ∧ Binary64.real j = some u ∧ V ⊆ Set.Icc l u

structure ExactList (xs : List Ratio) (V : Set ℝ) : Prop where
  attained : ∀ z ∈ xs, 0 < z.den ∧ ∃ v ∈ V, z.value = v*(scale:ℝ)^7
  bounds : ∀ v ∈ V, ∃ a ∈ xs, ∃ b ∈ xs, a.value ≤ v*(scale:ℝ)^7 ∧ v*(scale:ℝ)^7 ≤ b.value

variable {xs : List Ratio} {V : Set ℝ}

private theorem covers_of {L U : Int} {l u : ℝ} (hl : (L:ℝ) = l*scale)
    (hu : (U:ℝ) = u*scale) (hs : ExactList xs V) (h : V ⊆ Set.Icc l u) :
    xs.all (covers L U) = true := by
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨hd,v,hv,he⟩ := hs.attained z hz
  have hp : 0 < (z.den:ℝ) := by exact_mod_cast hd
  have hn := (div_eq_iff hp.ne').mp he
  obtain ⟨ha,hb⟩ := h hv
  have hmul := mul_pos (pow_pos scale_pos 7) hp
  have hab : (L:ℝ)*scale^6*z.den ≤ z.num ∧ (z.num:ℝ) ≤ (U:ℝ)*scale^6*z.den := by
    rw [hl,hu,hn]
    constructor
    · convert mul_le_mul_of_nonneg_right ha hmul.le using 1 <;> ring
    · convert mul_le_mul_of_nonneg_right hb hmul.le using 1 <;> ring
  apply decide_eq_true
  exact ⟨hd,by exact_mod_cast hab⟩

private theorem selected (d : Bool) {a : Ratio} (hs : ExactList (a::xs) V) :
    let z := xs.foldl (choose d) a
    0 < z.den ∧ ∃ v ∈ V, z.value = v*(scale:ℝ)^7 ∧ ∀ y ∈ V, before d v y := by
  obtain ⟨hm,hmin⟩ := select_spec d xs a (fun z h => (hs.attained z h).1)
  obtain ⟨hd,v,hv,he⟩ := hs.attained _ hm
  refine ⟨hd,v,hv,he,fun y hy => ?_⟩
  obtain ⟨l,hl,u,hu,le,ge⟩ := hs.bounds y hy
  cases d
  · apply (mul_le_mul_right (pow_pos scale_pos 7)).mp
    rw [← he]
    exact ge.trans (hmin _ hu)
  · apply (mul_le_mul_right (pow_pos scale_pos 7)).mp
    rw [← he]
    exact le_trans (hmin _ hl) le

/-- The selected endpoints round outward to the least finite enclosure.
The final all-candidates check cannot veto this pair. -/
theorem rounded_complete (hne : V.Nonempty) (hs : ExactList xs V) (hf : Fits V) :
    ∃ B, rounded id id xs = some B ∧ Tightest B V := by
  cases xs with
  | nil =>
    obtain ⟨y,hy⟩ := hne
    obtain ⟨_,h,_⟩ := hs.bounds y hy
    contradiction
  | cons a xs =>
    obtain ⟨i,j,c,d,hi,hj,hcd⟩ := hf
    obtain ⟨pl,l,hl,el,minimal⟩ := selected true hs
    obtain ⟨pu,u,hu,eu,maximal⟩ := selected false hs
    obtain ⟨w,hw,b,wb,blo,ble⟩ := propose_best true pl el ⟨i,c,hi,(hcd hl).1⟩
    obtain ⟨z,hz,t,zt,thi,tle⟩ := propose_best false pu eu ⟨j,d,hj,(hcd hu).2⟩
    have box : V ⊆ Set.Icc b t := fun y hy =>
      ⟨le_trans blo (minimal y hy),le_trans (maximal y hy) thi⟩
    refine ⟨⟨w,z⟩,?_,b,t,wb,zt,box,?_⟩
    · obtain ⟨L,hL,eL⟩ := GradientOptimal.shifted_exact wb
      obtain ⟨U,hU,eU⟩ := GradientOptimal.shifted_exact zt
      have ca := covers_of eL eU hs box
      have eq (dir : Bool) : choose dir a a = a := by simp [choose]
      simp only [rounded,List.head?_cons,List.foldl_cons,eq,hw,hz,Bind.bind,Option.bind,
        id_eq,hL,hU,ca,↓reduceIte,Pure.pure]
    · intro i j c d hi hj hv
      exact ⟨ble i c hi (hv hl).1,tle j d hj (hv hu).2⟩

end Selection

section Network
variable {n h k : ℕ} {I : Box Int n} {D : Set (Vec n)}
  {p : ReluTwoHidden.Params n h k} {t : ℝ} {m : Model n h k}

/-- Nonvanishing everywhere suffices. No masks or sign certificates
are required as input. -/
def Stable (p : ReluTwoHidden.Params n h k) (D : Set (Vec n)) : Prop :=
  ∀ y ∈ D, (∀ j, ReluTwoHidden.firstPreactivation p y j ≠ 0) ∧
    (∀ l, ReluTwoHidden.secondPreactivation p y l ≠ 0)

noncomputable def scaled (y : Vec n) : Vec n := fun i => y i*scale

structure InputBox (D : Set (Vec n)) (I : Box Int n) : Prop where
  nonempty : D.Nonempty
  image : scaled '' D = Set.Icc (low I) (high I)

theorem input_box {F : Type} {bits : F → Word} {X : Box F n}
    (hx : (domain (decode bits) X).Nonempty) :
    InputBox (domain (decode bits) X) (GradientOptimal.box bits X) := by
  refine ⟨hx,?_⟩
  let I := GradientOptimal.box bits X
  obtain ⟨y,hy⟩ := hx
  have h (z : Vec n) : z ∈ domain (decode bits) X ↔ scaled z ∈ Set.Icc (low I) (high I) := by
    have iff (i : Fin n) : Contains (decode bits) (X i) (z i) ↔
        low I i ≤ scaled z i ∧ scaled z i ≤ high I i := by
      obtain ⟨l,u,hl,hu,_⟩ := hy i
      simp only [low,high,I,GradientOptimal.box,scaled,GradientOptimal.read_eq hl,
        GradientOptimal.read_eq hu,mul_le_mul_right scale_pos]
      constructor
      · rintro ⟨a,b,ha,hb,hab⟩
        cases Option.some.inj (hl.symm.trans ha)
        cases Option.some.inj (hu.symm.trans hb)
        exact hab
      · exact fun hz => ⟨l,u,hl,hu,hz⟩
    exact ⟨fun hz => ⟨fun i => ((iff i).mp (hz i)).1,fun i => ((iff i).mp (hz i)).2⟩,
      fun hz i => (iff i).mpr ⟨hz.1 i,hz.2 i⟩⟩
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (h z).mp hz
  · intro hz
    let z := fun i => x i / scale
    have eq : scaled z = x := funext fun i => div_mul_cancel₀ _ scale_pos.ne'
    exact ⟨z,(h z).mpr (eq.symm ▸ hz),eq⟩

private theorem InputBox.mem (h : InputBox D I) {y} (hy : y ∈ D) :
    scaled y ∈ Set.Icc (low I) (high I) := by
  rw [← h.image]
  exact ⟨_,hy,rfl⟩

private theorem InputBox.le (h : InputBox D I) : low I ≤ high I := by
  obtain ⟨_,hy⟩ := h.nonempty
  exact (h.mem hy).1.trans (h.mem hy).2

private theorem activate_iff {a : Factor n} (hi : low I ≤ high I) :
    (∃ g, activate I a = some g) ↔ ∀ x ∈ Set.Icc (low I) (high I), val a x ≠ 0 := by
  constructor
  · rintro ⟨g,hg⟩ x hx
    have hb := bounds a hx
    unfold activate at hg
    split at hg
    · rename_i hp
      exact ((Int.cast_pos.mpr hp).trans_le hb.1).ne'
    split at hg <;> try contradiction
    rename_i hn
    exact (hb.2.trans_lt (Int.cast_lt_zero.mpr hn)).ne
  intro h
  unfold activate
  split
  · exact ⟨_,rfl⟩
  rename_i hl
  split
  · exact ⟨_,rfl⟩
  rename_i hu
  have hc : Continuous (val a) := by
    unfold val LinearModelInference.predict IntervalDotProduct.dot
    fun_prop
  have inside (f : Fin n → Bool) :
      (fun i => if f i then high I i else low I i) ∈ Set.Icc (low I) (high I) := by
    constructor <;> intro i <;> dsimp only <;> split <;> first | exact hi i | exact le_rfl
  have l := (Int.cast_nonpos (R := ℝ)).mpr (le_of_not_gt hl)
  have u := (Int.cast_nonneg (R := ℝ)).mpr (le_of_not_gt hu)
  rw [corner_val] at l u
  obtain ⟨x,hx,hz⟩ := (convex_Icc (𝕜 := ℝ) (low I) (high I)).isPreconnected.intermediate_value
    (inside _) (inside _) hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨l,u⟩)
  exact (h x hx hz).elim

private theorem layer_iff {A : Type} {f : Fin h → Option A} :
    (∃ g, DirectedReluProgram.collect (m := Id) f = some g) ↔ ∀ i, ∃ a, f i = some a := by
  constructor
  · rintro ⟨g,hg⟩ i
    exact ⟨_,DirectedRelu.collect_sound hg i⟩
  induction h with
  | zero => exact fun _ => ⟨_,rfl⟩
  | succ n ih =>
    intro h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨g,hg⟩ := ih (f := fun i => f i.succ) (fun i => h i.succ)
    simp only [DirectedReluProgram.collect,Bind.bind,Pure.pure,ha,hg]
    exact ⟨_,rfl⟩

private theorem layer_sign (hi : InputBox D I) {a : Factor n} {f : Vec n → ℝ}
    {s : ℝ} (hs : 0 < s) (he : ∀ y ∈ D, val a (scaled y) = f y*s) :
    (∃ g, activate I a = some g) ↔ ∀ y ∈ D, f y ≠ 0 := by
  rw [activate_iff hi.le,← hi.image]
  constructor
  · intro hh y hy
    simpa only [he y hy,ne_eq,mul_eq_zero,hs.ne',or_false] using hh _ ⟨y,hy,rfl⟩
  · rintro hh _ ⟨y,hy,rfl⟩
    rw [he y hy]
    exact mul_ne_zero (hh y hy) hs.ne'

theorem factors_iff (hi : InputBox D I) (hm : Represents scale m p t) :
    (∃ G, factors (M := Id) m I = some G) ↔ Stable p D := by
  let f := fun j => activate I ⟨m.b j*scale,Vector.ofFn (m.W j)⟩
  have h1 (j) : (∃ g, f j = some g) ↔ ∀ y ∈ D, ReluTwoHidden.firstPreactivation p y j ≠ 0 :=
    layer_sign hi (pow_pos scale_pos 2) (fun y _ => first_val hm (fun i => rfl) j)
  simp only [factors,Bind.bind,Pure.pure]
  cases ha : DirectedReluProgram.collect (m := Id) f with
  | none =>
    have bad : ¬Stable p D := by
      intro h
      obtain ⟨_,hh⟩ := layer_iff.mpr (fun j => (h1 j).mpr fun y hy => (h y hy).1 j)
      rw [ha] at hh
      contradiction
    simp [bad]
  | some a =>
    have hfirst (y) (hy : y ∈ D) (j) := (h1 j).mp ⟨_,DirectedRelu.collect_sound ha j⟩ y hy
    have act (y) (hy : y ∈ D) (j) : val (a j).2 (scaled y) =
        ReluTwoHidden.firstActivation p y j * (scale:ℝ)^2 :=
      (active (hi.mem hy) (pow_pos scale_pos 2) (first_val hm (fun i => rfl) j)
        (DirectedRelu.collect_sound ha j)).2
    let g := fun l => activate I (linear (m.U l) (m.d l*scale^2) fun j => (a j).2)
    have h2 (l) : (∃ v, g l = some v) ↔ ∀ y ∈ D, ReluTwoHidden.secondPreactivation p y l ≠ 0 :=
      layer_sign hi (pow_pos scale_pos 3) (fun y hy => second_val hm (act y hy) l)
    have hiff : Stable p D ↔ ∃ b, DirectedReluProgram.collect (m := Id) g = some b := by
      rw [layer_iff]
      exact ⟨fun h l => (h2 l).mpr fun y hy => (h y hy).2 l,
        fun h y hy => ⟨hfirst y hy,fun l => (h2 l).mp (h l) y hy⟩⟩
    rw [hiff]
    dsimp only
    cases hb : DirectedReluProgram.collect (m := Id) g <;> unfold g at hb <;> simp [hb]

def rangeOf (D : Set (Vec n)) (p : ReluTwoHidden.Params n h k) (t : ℝ) (q : Coord n h k) :=
  (fun y => q.get (ReluTwoHidden.gradient p y t)) '' D

theorem exact_sweep (hi : InputBox D I) (hm : Represents scale m p t)
    {G : Coord n h k → Factor n × Factor n} (hg : factors (M := Id) m I = some G)
    (q : Coord n h k) : ExactList (sweep I (G q).1 (G q).2) (rangeOf D p t q) := by
  constructor
  · intro z hz
    obtain ⟨hd,x,hx,he⟩ := sweep_attained hi.le hz
    rw [← hi.image] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨hd,_,⟨y,hy,rfl⟩,he.trans (factors_sound hm (hi.mem hy) (fun _ => rfl) hg q)⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [← factors_sound hm (hi.mem hy) (fun _ => rfl) hg q]
    exact sweep_cover _ _ (hi.mem hy)

private theorem fits_of_success {xs : List Ratio} {V : Set ℝ} {B : Bounds Word}
    (hs : ExactList xs V) (hr : rounded id id xs = some B) : Fits V := by
  obtain ⟨l,u,hl,hu,all⟩ := rounded_sound hr
  refine ⟨B.lo,B.hi,l,u,hl,hu,?_⟩
  intro v hv
  obtain ⟨a,ha,b,hb,la,ub⟩ := hs.bounds v hv
  have pos := pow_pos scale_pos 7
  exact ⟨(mul_le_mul_right pos).mp ((all _ ha).1.trans la),
    (mul_le_mul_right pos).mp (ub.trans (all _ hb).2)⟩

private theorem map_spec {A B : Type} (f : A → Option B) (xs : List A) :
    (∃ ys, xs.mapM f = some ys) ↔ ∀ a ∈ xs, ∃ b, f a = some b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons,List.forall_mem_cons,← ih]
    cases f x <;> cases xs.mapM f <;> simp

private theorem map_pairs {A B : Type} {f : A → Option B} {xs : List A} {ys : List B}
    (h : xs.mapM f = some ys) : List.Forall₂ (fun a b => f a = some b) xs ys := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases ha : f x <;> cases hb : xs.mapM f <;> simp [ha,hb] at h
    subst ys
    exact .cons ha (ih hb)

def AllFit (D : Set (Vec n)) (p : ReluTwoHidden.Params n h k) (t : ℝ) :=
  ∀ q, Fits (rangeOf D p t q)

theorem direct_iff (hi : InputBox D I) (hm : Represents scale m p t) :
    (∃ R, direct (M := Id) m I = some R) ↔ Stable p D ∧ AllFit D p t := by
  simp only [direct,Bind.bind,Pure.pure]
  cases hg : factors (M := Id) m I with
  | none =>
    have hn : ¬ Stable p D := by rw [← factors_iff hi hm,hg]; simp
    simp [hn]
  | some G =>
    have h := (factors_iff hi hm).mp ⟨G,hg⟩
    simp only [h,true_and,map_spec]
    constructor
    · intro ht q
      obtain ⟨B,hb⟩ := ht q (GradientOptimal.mem_coordinates q)
      exact fits_of_success (exact_sweep hi hm hg q) hb
    · intro hf q _
      obtain ⟨B,hb,_⟩ := rounded_complete (hi.nonempty.image _) (exact_sweep hi hm hg q) (hf q)
      exact ⟨B,hb⟩

/-- The fit hypothesis means only that all values are between the
most negative and the most positive finite words. -/
theorem fits_iff (V : Set ℝ) : Fits V ↔
    ∃ l u, Binary64.real 0xffefffffffffffff = some l ∧
      Binary64.real 0x7fefffffffffffff = some u ∧ V ⊆ Set.Icc l u := by
  constructor
  · rintro ⟨i,j,a,b,hi,hj,h⟩
    obtain ⟨l,hl⟩ := (key_word true false (i := firstKey) (by unfold InKeys firstKey lastKey; constructor <;> decide)).2
    obtain ⟨u,hu⟩ := (key_word true false (i := lastKey) (by unfold InKeys firstKey lastKey; constructor <;> decide)).2
    have left := (GradientOptimal.order hl hi).mp (key_ok hi).1
    have right := (GradientOptimal.order hj hu).mp (key_ok hj).2
    exact ⟨l,u,hl,hu,fun v hv => ⟨left.trans (h hv).1,(h hv).2.trans right⟩⟩
  · rintro ⟨l,u,hl,hu,h⟩
    exact ⟨_,_,_,_,hl,hu,h⟩

/-- The whole list, in the native gradient coordinate order. -/
def OptimalTable (D : Set (Vec n)) (p : ReluTwoHidden.Params n h k) (t : ℝ)
    (R : List (Bounds Word)) : Prop :=
  List.Forall₂ (fun q B => Tightest B (rangeOf D p t q)) (GradientOptimal.coordinates n h k) R

theorem direct_optimal (hi : InputBox D I) (hm : Represents scale m p t)
    {R : List (Bounds Word)} (hr : direct (M := Id) m I = some R) :
    (∀ y ∈ D, HasFDerivAt (ReluTwoHidden.loss y t)
      (ReluTwoHidden.pairing (ReluTwoHidden.gradient p y t)) p) ∧ OptimalTable D p t R := by
  obtain ⟨hs,hf⟩ := (direct_iff hi hm).mp ⟨R,hr⟩
  refine ⟨fun y hy => ReluTwoHidden.hasFDerivAt_loss _ _ _ (hs y hy).1 (hs y hy).2,?_⟩
  obtain ⟨G,hg⟩ := (factors_iff hi hm).mpr hs
  simp only [direct,Bind.bind,Pure.pure,hg] at hr
  apply List.Forall₂.imp _ (map_pairs hr)
  intro q B hb
  obtain ⟨P,hp,h⟩ := rounded_complete (hi.nonempty.image _) (exact_sweep hi hm hg q) (hf q)
  cases Option.some.inj (hb.symm.trans hp)
  exact h

/-- For any finite decoded network and nonempty closed input box,
nonvanishing preactivations and finite-range extrema suffice. No
directed arithmetic success, witness oracle, or rounding assumptions. -/
theorem binary64_complete {F : Type} {bits : F → Word} {X : Box F n}
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F}
    (hm : GradientAffine.Model (decode bits) p t W b U d v c T)
    (hx : (domain (decode bits) X).Nonempty)
    (hs : Stable p (domain (decode bits) X))
    (hf : AllFit (domain (decode bits) X) p t) :
    ∃ R, direct (M := Id) (model bits W b U d v c T) (GradientOptimal.box bits X) = some R ∧
      (∀ y ∈ domain (decode bits) X, HasFDerivAt (ReluTwoHidden.loss y t)
        (ReluTwoHidden.pairing (ReluTwoHidden.gradient p y t)) p) ∧
      OptimalTable (domain (decode bits) X) p t R := by
  have hi := input_box hx
  have hr := GradientOptimal.model_rep hm
  obtain ⟨R,hR⟩ := (direct_iff hi hr).mpr ⟨hs,hf⟩
  exact ⟨R,hR,direct_optimal hi hr hR⟩

end Network
end GeneralizedIntervalArithmetic.GradientRational
