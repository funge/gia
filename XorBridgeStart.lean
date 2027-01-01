import XorBridgePath

namespace GeneralizedIntervalArithmetic.XorBridge
open XorGrid XorTail XorTail.Series XorOrbit
noncomputable section

def amplify (i : I) : I := (i.1*scale prec,i.2*scale prec)
def restore (i : I) : I := (rnd false i.1 (scale prec),rnd true i.2 (scale prec))
def sigmoidI (i : I) := restore (XorFast.act (prec+prec) (amplify i))

theorem sigmoid_mem {i : I} {x : ℝ} (h : In i x) :
    In (sigmoidI i) (LogisticModelInference.sigmoid x) := by
  have sc : (scale (prec+prec):ℝ)=(scale prec:ℝ)*scale prec := by
    rw [← Nat.cast_mul]; rfl
  have a : Enc (prec+prec) (amplify i) x := by
    unfold Enc amplify
    simp only [Int.cast_mul,Int.cast_natCast,sc,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right h.1 (pos _).le,mul_le_mul_of_nonneg_right h.2 (pos _).le⟩
  obtain ⟨l,r⟩ := ends (XorFast.act_sound a)
  unfold val at l r
  rw [sc,← div_div] at l r
  exact en (le_trans (rounding _ false _ _) l) (le_trans r (rounding _ true _ _))

def dec (k : ℤ) := range k (k+1) (10^13)
theorem dec_mem {x : ℝ} {k : ℤ} (h : XorPeak.DecimalBox x k) : In (dec k) x := by
  apply enclose
  rw [div_le_iff₀ (by positivity : 0 < ((10^13:ℕ):ℝ)),
      le_div_iff₀ (by positivity : 0 < ((10^13:ℕ):ℝ))]
  push_cast
  norm_num [XorPeak.DecimalBox] at h; exact h

def seedV := neg (dec (-194871868759386))
def sqrtTime := prod (range 100 100) (sqrtI (range 10 10))
def initial : Vec I :=
  let d := neg (dec (-92476427524229))
  let w := neg (dec (-90864186344896))
  let b := dec 36636982509855
  let c := dec 139648294710782
  let a := sigmoidI b
  let f := sigmoidI (sub b w)
  let g := sigmoidI (sub b (prod (range 2 2) w))
  let v2 := prod seedV seedV
  let P := prod v2 (sigmoidI (neg b))
  let Q := prod v2 f
  let rowI := fun i => let e := sigmoidI (neg i); half (prod (range 100000 100000) (prod e e))
  let A := prod v2 (sub (rowI (sub (prod seedV a) c)) (range 2 2))
  let B := prod v2 (sub (rowI (sub (sub c d) (prod seedV f))) (range 9 9 2))
  let C := prod v2 (sub (rowI (add (sub (prod (range 2 2) d) c) (prod seedV g))) (range 11 11 2))
  let H := add (add A (prod (range 2 2) B)) C
  ![sub (add A (prod (range 7 7 25) B)) (prod (range 1 1 5) H),
    sub (add B (prod (range 4 4 25) A)) (prod (range 59 59 200) H),H,
    sub (sub (range 36 36) (prod (range 2 2) P)) (prod (range 9 9) Q),
    sub P (prod (range 45 45 8) Q),prod v2 (invI sqrtTime)]

private theorem num_mem (n : ℕ) : In (range n n) n := by apply enclose; norm_num
theorem fraction (a b : ℕ) : In (range a a b) ((a:ℝ)/b) := by apply enclose; norm_num

private theorem batch_mem {a : I} {x : ℝ} (h : In a x) :
    let e := sigmoidI (neg a)
    In (half (prod (range 100000 100000) (prod e e))) (row (100000:ℕ) x) := by
  have z := sigmoid_mem (neg_mem h)
  rw [XorTail.row,sq]
  exact half_mem (times (num_mem 100000) (times z z))

theorem initial_mem :
    In seedV (state 100000).s.v ∧ ∀ i, In (initial i) (coords (state 100000) i) := by
  obtain ⟨d,w,b,v,c⟩ := XorPeak.restart
  have D := neg_mem (dec_mem d)
  have W := neg_mem (dec_mem w)
  have V := neg_mem (dec_mem v)
  rw [neg_neg] at D W V
  have T : In (range 2 2) 2 := by apply enclose; norm_num
  have B := dec_mem b
  have C := dec_mem c
  have a := sigmoid_mem B
  have f := sigmoid_mem (minus B W)
  have g := sigmoid_mem (minus B (times T W))
  have v2 := times V V
  rw [← sq] at v2
  have P := times v2 (sigmoid_mem (neg_mem B))
  have Q := times v2 f
  have u := times v2 (minus (batch_mem (minus (times V a) C)) T)
  have j := times v2 (minus (batch_mem (minus (minus C D) (times V f))) (fraction 9 2))
  have k := times v2 (minus (batch_mem (plus (minus (times T D) C) (times V g))) (fraction 11 2))
  have H := plus (plus u (times T j)) k
  have time : In sqrtTime (Real.sqrt ((100000:ℕ):ℝ)) := by
    have q := times (num_mem 100) (root_mem (num_mem 10) (by decide +kernel)).1
    rw [show ((100000:ℕ):ℝ) = ((100:ℕ):ℝ)^2*(10:ℕ) by norm_num,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (100:ℕ))]
    exact q
  refine ⟨V,?_⟩
  intro i
  fin_cases i
  · exact minus (plus u (times (fraction 7 25) j)) (times (show In (range 1 1 5) (1/5) by apply enclose; norm_num) H)
  · exact minus (plus j (times (fraction 4 25) u)) (times (fraction 59 200) H)
  · exact H
  · exact minus (minus (num_mem 36) (times T P)) (times (num_mem 9) Q)
  · have e := minus P (times (fraction 45 8) Q)
    rw [div_mul_eq_mul_div] at e
    exact e
  · have e := times v2 (inv_mem time (by decide +kernel))
    rw [← div_eq_mul_inv] at e
    exact e

def starts (s : Slab) :=
  let T := sub seedV (pt s.lo)
  decide (0 ≤ T.1 ∧ T.2 ≤ s.len) &&
    every fun i => decide (mag (sub (initial i) (s.center i T)) ≤ (s.rad i T).1)

theorem start {s : Slab} (h : starts s = true) : s.holds (state 100000) := by
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨v,m⟩ := initial_mem
  have t := minus v (exactI s.lo)
  refine ⟨by change (100000:ℝ) ≤ ((100000:ℕ):ℝ); norm_num,(state 100000).s.v-real s.lo,⟨?_,?_⟩,?_,?_⟩
  · exact (real_zero.symm.le.trans (real_mono h.1.1)).trans (limits t).1
  · exact (limits t).2.trans (real_mono h.1.2)
  · ring
  · intro i
    have z := decide_eq_true_eq.mp (all_axes h.2 i)
    exact (abs_mem (minus (m i) (Slab.center_mem (s := s) i t))).trans
      ((real_mono z).trans (limits (Slab.rad_mem (s := s) i t)).1)

end
end GeneralizedIntervalArithmetic.XorBridge
