import XorLag

namespace GeneralizedIntervalArithmetic.XorForcing
open XorDrift XorRows XorMargins XorLag XorHidden XorTightRate
open Filter Topology
noncomputable section

-- At scale W = v² / log log t only the lag of P and Q contributes.
private theorem hj : Jet W H 20 (-92080/729) :=
  ((pj.mul ((Jet.fixed W 1).sub uj.coarse)).mul Aj.coarse).map
    (by norm_num) (by norm_num) fun _ => rfl

private theorem ij : Jet W I 8 (-36832/729) :=
  ((qj.mul ((Jet.fixed W 1).sub fj.coarse)).mul Bj.coarse).map
    (by norm_num) (by norm_num) fun _ => rfl

private theorem bj : Jet W (fun n => v n*(time n*db n)) 4 (-18416/729) :=
  ((hj.sub (ij.smul 2)).add Jj.coarse).map
    (by norm_num) (by norm_num) fun n => (db_eq n).symm

private theorem dj : Jet W (fun n => v n*(time n*du n)) 4 (-18416/729) :=
  (((ij.smul 3).sub hj).sub (Jj.coarse.smul 2)).map
    (by norm_num) (by norm_num) fun n => (du_eq n).symm

private theorem lj : Jet W lossV 36 (-18416/81) :=
  (((pj.mul Aj.coarse).add ((qj.smul 2).mul Bj.coarse)).sub
    (Gsmall.coarse.mul Cj.coarse)).map (by norm_num) (by norm_num) fun _ => rfl

private theorem moved {r d : SeqR} {a b c e : ℝ}
    (h : Jet V r 0 a) (p : Jet W (fun n => V n*r n) a b)
    (q : Jet W (fun n => v n*(time n*d n)) c e) (st : Step r d) :
    Jet W (move r d) (a*(2-c)) (b*(2-c)-a*e) := by
  obtain ⟨k,t⟩ := slow_delta q.base
  have l : Jet V (fun n => (v (n+1)-v n)*(time n*d n)) 0 0 :=
    Jet.zero (adjust ((negligible vl 2).mul k) (by ring) fun n => by unfold V; ring) Vt
  exact (p.mul (vj.coarse.sub ((fac_expansion h t st).coarse.mul (q.add l.coarse)))).map
    (by ring) (by ring) fun _ => rfl

theorem xj : Jet W X (-16) (-36832/243) :=
  (((Jet.fixed W 0).sub lj).sub (moved uj pj bj su)).map
    (by norm_num) (by norm_num) fun n => by unfold X; ring

theorem yj : Jet W Y (32/9) (-147328/2187) :=
  ((Jet.fixed W 0).sub (moved fj qj dj sf)).map
    (by norm_num) (by norm_num) fun n => by unfold Y; ring

theorem tj : Jet W T 0 0 := by
  have h : Jet W (fun n => v n*(time n*dg n)) 12 (3*(-18416/729)) := by
    refine (bj.add (dj.smul 2)).map (by norm_num) (by norm_num) fun n => ?_
    unfold dg; ring
  exact (moved gj Gsmall.coarse h sg).map (by ring) (by ring) fun _ => rfl

def error (p a : SeqR) (c : ℝ) (n : ℕ) :=
  residual p n-(a n-m p n)-2*(m p n-c)*(D p n-1/2)

private theorem small {p a : SeqR} {c k : ℝ} (h : Row p a c)
    (e : Lim (dev p c k) 0) (d : Lim (drift p) 0) :
    Lim (fun n => W n*(V n*error p a c n)) 0 := by
  have l := (h.rem.term.sub h.gap.term).sub
    ((((massJet h e).1.term).mul d).const_mul 2)
  refine adjust (l.div_atTop ltTop) rfl fun n => ?_
  unfold W Z error drift
  ring

def excess (n : ℕ) := m x n+2*m y n+m z n-33/2

theorem forcing : Lim (fun n => W n*(V n*(D excess n+excess n))) (147328/81) := by
  obtain ⟨a,b,c⟩ := settled
  have hx : Lim (drift x) 0 :=
    adjust (ex.add (((a.const_mul 2).sub (b.const_mul 2)).add c)) (by ring) fun n => by ring
  have hy : Lim (drift y) 0 :=
    adjust (ey.add ((a.neg.add (b.const_mul 3)).sub (c.const_mul 2))) (by ring) fun n => by ring
  have hz : Lim (drift z) 0 :=
    adjust (ez.add ((a.sub (b.const_mul 4)).add (c.const_mul 3))) (by ring) fun n => by ring
  have l := ((small rx a hx).add ((small ry b hy).const_mul 2)).add (small rz c hz)
  have q := ((xj.term.const_mul 4).add (yj.term.const_mul 18)).add (tj.term.const_mul 11)
  refine adjust (l.sub q) (by norm_num) fun n => ?_
  have ed : D excess n = D (m x) n+2*D (m y) n+D (m z) n := by
    simp only [D,excess]; ring
  rw [ed]
  unfold excess error residual
  linear_combination 4 * W n * dx n + 18 * W n * dy n + 11 * W n * dz n

end
end GeneralizedIntervalArithmetic.XorForcing
