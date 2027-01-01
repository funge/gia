import XorBridgeField
import XorBridgeFace

namespace GeneralizedIntervalArithmetic.XorBridge
open XorTail XorTail.Frame XorTail.Series XorGrid
noncomputable section

theorem next_coords {p : Frame} (hn : 0 < p.n) (hv : 0 < p.s.v) (v : 0 < p.V) (i : Axis) :
    coords p.next i=coords p i+p.h*p.V*slopes p i := by
  obtain ⟨u,w,l,k⟩ := changes hn hv
  have h := (loss hn hv).2
  have d := drift_eq hn hv
  fin_cases i <;> simp [coords,slopes,u,w,l,k,h,d] <;> field_simp <;> ring

namespace Slab
variable (s : Slab)

def holds (p : Frame) :=
  100000 ≤ p.n ∧ ∃ t, t ∈ Set.Icc (0:ℝ) (real s.len) ∧ p.s.v=real s.lo+t ∧ s.region t (coords p)

def exitBox (p : Frame) :=
  100000 ≤ p.n ∧ ∃ t, t ∈ Set.Icc (0:ℝ) (real s.over) ∧ p.s.v=real s.hi+t ∧
    s.region (real s.len+t) (coords p)

variable {s}

theorem step (h : s.valid = true) {p : Frame} (inside : s.holds p) :
    p.next.S < p.S ∧ (s.holds p.next ∨ s.exitBox p.next) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨okV,okStep⟩,okD⟩,lo,len,_,v,j,d⟩,test⟩ := h
  obtain ⟨clock,t,ht,eq,r⟩ := inside
  have hn : 0 < p.n := by linarith
  have hv : 0 < p.s.v := by linarith [real_pos lo,ht.1]
  have valV : Represents (s.args t (coords p)) s.v p.s.v := eq.symm ▸ v_mem ht
  obtain ⟨m,e,sign,g⟩ := field_sound hn hv valV (y_mem ht r)
  have pos := (real_pos v).trans_le (limits (m okV).1).1
  have drop := (real_pos d).trans_le (limits (certify ht r sign okD)).1
  have hp : 0 < p.h := by unfold Frame.h; positivity
  have ne : p.h*p.V ∈ Set.Icc (0:ℝ) (real s.over) :=
    ⟨(mul_pos hp pos).le,(limits (e okStep).1).2.trans (real_mono j)⟩
  have bound : s.region (t+p.h*p.V) (coords p.next) := by
    intro i
    rw [next_coords hn hv pos]
    exact advance_axis (real_pos len) ht ne r (all_axes test) (g i)
  have n' : 100000 ≤ p.next.n := by change 100000 ≤ p.n+1; linarith
  have v' : p.next.s.v=real s.lo+(t+p.h*p.V) := by
    change p.s.v+p.s.dv=_
    rw [(increments hn hv).1,eq,add_assoc]
  constructor
  · rw [(loss hn hv).1]
    have ha : 0 < p.a := by unfold Frame.a Frame.x; positivity
    exact sub_lt_self _ (mul_pos (mul_pos hp ha) drop)
  · rcases le_total (t+p.h*p.V) (real s.len) with l|l
    · exact .inl ⟨n',_,⟨add_nonneg ht.1 ne.1,l⟩,v',bound⟩
    · right
      refine ⟨n',t+p.h*p.V-real s.len,⟨sub_nonneg.mpr l,by linarith [ht.2,ne.2]⟩,?_,?_⟩
      · rw [len_eq]
        linarith
      · rw [add_sub_cancel]
        exact bound
  where len_eq : real s.len=real s.hi-real s.lo := real_sub _ _

abbrev nests (a b : Slab) (i : Axis) (z : ℤ) :=
  let t := pt (a.len+z)
  let u := pt z
  mag (sub (a.center i t) (b.center i u)) + (a.rad i t).2 ≤ (b.rad i u).1

def link (a b : Slab) := decide (a.hi=b.lo ∧ a.over ≤ b.len) &&
  every (fun i => decide (nests a b i 0 ∧ nests a b i a.over))

private theorem fit {a b : Slab} {i : Axis} {z : ℤ} (h : nests a b i z) :
    |a.alpha i (real a.len+real z)-b.alpha i (real z)|+a.radius i (real a.len+real z)
      ≤ b.radius i (real z) := by
  rw [← real_add]
  have h1 := abs_mem (minus (center_mem (s := a) i (exactI (a.len+z)))
    (center_mem (s := b) i (exactI z)))
  have h2 := (limits (rad_mem (s := a) i (exactI (a.len+z)))).2
  have u := real_mono h
  rw [real_add] at u
  exact (add_le_add h1 h2).trans (u.trans (limits (rad_mem (s := b) i (exactI z))).1)

private theorem shift {a b : Slab} {i : Axis} {t : ℝ} (w : t ∈ Set.Icc (0:ℝ) (real a.over))
    (h : nests a b i 0 ∧ nests a b i a.over) :
    |a.alpha i (real a.len+t)-b.alpha i t|+a.radius i (real a.len+t) ≤ b.radius i t := by
  have s := fit h.1
  rw [real_zero] at s
  rcases w.1.eq_or_lt with l|l
  · rwa [← l]
  have u := fit h.2
  rw [← le_sub_iff_add_le,abs_le] at s u ⊢
  have f (c d : ℝ) (a0 : c+0*d ≤ 0) (a1 : c+real a.over*d ≤ 0) : c+t*d ≤ 0 := by
    simpa using lerp (c := 0) (d := 0) (l.trans_le w.2) w (by simpa using a0) (by simpa using a1)
  unfold alpha radius at s u ⊢
  constructor
  · have q := f (-(real (b.r i)-real (a.r i)-real a.len*real (a.B i))-
        (real (a.a i)+real a.len*real (a.b i)-real (b.a i)))
      (-real (b.B i)+real (a.B i)-real (a.b i)+real (b.b i)) (by linarith [s.1]) (by linarith [u.1])
    linarith
  · have q := f (real (a.a i)+real a.len*real (a.b i)-real (b.a i)-
        (real (b.r i)-real (a.r i)-real a.len*real (a.B i)))
      (real (a.b i)-real (b.b i)-real (b.B i)+real (a.B i)) (by linarith [s.2]) (by linarith [u.2])
    linarith

theorem transfer {a b : Slab} (h : link a b = true) {p : Frame} (e : a.exitBox p) :
    b.holds p := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨n,t,w,v,r⟩ := e
  refine ⟨n,t,⟨w.1,w.2.trans (real_mono h.1.2)⟩,by rw [v,h.1.1],?_⟩
  intro i
  have q := shift (b := b) w (decide_eq_true_eq.mp (all_axes h.2 i))
  exact (abs_sub_le _ (a.alpha i (real a.len+t)) _).trans (by linarith [r i])

end Slab
end
end GeneralizedIntervalArithmetic.XorBridge
