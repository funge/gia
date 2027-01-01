import XorBridgeStart

namespace GeneralizedIntervalArithmetic.XorBridge
open XorGrid XorTail XorTail.Series
noncomputable section

def endV (s : Slab) : I := (s.hi,s.hi+s.over)
def endI (s : Slab) (i : Axis) :=
  let t := (s.len,s.len+s.over)
  add (s.center i t) (sym (s.rad i t).2)

theorem end_mem {s : Slab} {p : Frame} (h : s.exitBox p) :
    In (endV s) p.s.v ∧ ∀ i, In (endI s i) (coords p i) := by
  obtain ⟨_,t,ht,v,r⟩ := h
  have m : In (s.len,s.len+s.over) (real s.len+t) :=
    closed (le_add_of_nonneg_right ht.1) (by rw [real_add]; exact add_le_add le_rfl ht.2)
  constructor
  · rw [v]
    exact closed (le_add_of_nonneg_right ht.1) (by rw [real_add]; exact add_le_add le_rfl ht.2)
  intro i
  have e := plus (Slab.center_mem (s := s) i m) (sym_mem
    ((r i).trans (limits (Slab.rad_mem (s := s) i m)).2))
  simpa using e

def finishTest (s : Slab) : Bool :=
  let v := endV s
  let x := invI v
  let z := endI s
  let a := sub (range 80 80 9) (prod (range 7 7 25) (range 16 16 9))
  let b := add (range (-16) (-16) 9) (prod (range 4 4 25) (range 80 80 9))
  let l := z 3
  let low := add (add (prod (range 8 8) l) (prod (range 111200 111200 81) (prod x x)))
    (prod (range 28 28) (prod x l))
  decide (0 < v.1 ∧ 250*scale prec ≤ v.1 ∧
    small (prod v (sub (z 0) a)) (-4) 12 ∧ small (prod v (sub (z 1) b)) (-1) 1 ∧
    (prod (range 1000 1000) (prod x x)).2 ≤ l.1 ∧
    (prod v l).2 ≤ 6*scale prec ∧ small (prod (prod v v) (z 4)) 0 90 ∧
    (prod (prod (prod v v) (prod v v)) (z 5)).2 ≤ scale prec ∧
    low.2 ≤ (z 2).1 ∧ (z 2).2 ≤ (prod (range 11 11) l).1)

private theorem le_check {a b : I} {x y : ℝ} (h : In a x) (g : In b y) (e : a.2 ≤ b.1) : x ≤ y :=
  (limits h).2.trans ((real_mono e).trans (limits g).1)

theorem finish {s : Slab} (test : finishTest s = true) {p : Frame}
    (e : s.exitBox p) : p.Region := by
  simp only [finishTest,decide_eq_true_eq] at test
  obtain ⟨pos,large,u,w,fl,ce,k,r,lo,hi⟩ := test
  obtain ⟨v,z⟩ := end_mem e
  have inv : In (invI (endV s)) p.x := by rw [Frame.x,one_div]; exact inv_mem v pos
  have L : In (endI s 3) p.L := z 3
  have H : In (endI s 2) p.H := z 2
  have a : In (sub (range 80 80 9) (prod (range 7 7 25) (range 16 16 9))) Frame.u0 := by
    have l := minus (fraction 80 9) (times (fraction 7 25) (fraction 16 9))
    convert l using 1
    unfold Frame.u0 Frame.mix
    norm_num
  have b : In (add (range (-16) (-16) 9) (prod (range 4 4 25) (range 80 80 9))) Frame.w0 := by
    have l := plus (show In (range (-16) (-16) 9) (-16/9) by apply enclose; norm_num)
      (times (fraction 4 25) (fraction 80 9))
    convert l using 1
    unfold Frame.w0 Frame.mix'
    norm_num
  have nat (n : ℕ) : In (range n n) (n:ℝ) := by apply enclose; norm_num
  have sqv := times v v
  have sqx := times inv inv
  refine ⟨e.1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have m := real_mono large
    have h : real (250 * (scale prec:ℤ))=250 := by
      rw [real,val,Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ (XorGrid.pos _).ne']
      norm_num
    exact h.ge.trans (m.trans (limits v).1)
  · simpa [Set.mem_Icc] using within (times v (minus (z 0) a)) _ _ u
  · simpa [Set.mem_Icc] using within (times v (minus (z 1) b)) _ _ w
  · simpa [sq] using le_check (times (nat 1000) sqx) L fl
  · have h := (limits (times v L)).2.trans (real_mono ce)
    change _ ≤ real (6*(scale prec:ℤ)) at h
    unfold real val at h
    rw [Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ (XorGrid.pos _).ne'] at h
    simpa [Frame.y] using h
  · simpa [Set.mem_Icc,Frame.kappa,sq] using within (times sqv (z 4)) _ _ k
  · have h := (limits (times (times sqv sqv) (z 5))).2.trans (real_mono r)
    rw [real_one] at h
    rw [Frame.rho,show p.s.v^4=p.s.v*p.s.v*(p.s.v*p.s.v) by ring]
    exact h
  · constructor
    · have h := le_check (plus (plus (times (nat 8) L) (times (fraction 111200 81) sqx))
        (times (nat 28) (times inv L))) H lo
      simpa [sq] using h
    · simpa using le_check H (times (nat 11) L) hi

end
end GeneralizedIntervalArithmetic.XorBridge
