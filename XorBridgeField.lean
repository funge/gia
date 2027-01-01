import XorBridgeSlope

namespace GeneralizedIntervalArithmetic.XorBridge
open XorTail XorTail.Frame XorOrbit
noncomputable section

namespace Represents
variable {y : Args} {a b c d e f : Form} {u v h m E t : ℝ}

theorem eq (z : ℝ) (hu : Represents y a u) (hz : u=z) : Represents y a z := hz ▸ hu

theorem n (y : Args) (i : ℕ) : Represents y (lit i) (i:ℝ) := by
  simpa using number y i 1

theorem remR (x : Represents y a u) (s : Represents y b v) (w : Represents y c h) :
    Represents y (remF a b c) (rem u v h (theta (h*v))) := by
  have T := (w.mulR s).thetaR
  have F := (n y 1).plusR ((w.mulR s).mulR T)
  have U := (n y 1).subR x
  have proof := ((U.mulR s).mulR (T.subR (U.mulR F))).divR
    ((n y 1).plusR (((w.mulR s).mulR U).mulR F))
  simpa only [Nat.cast_one] using proof

theorem changeR (x : Represents y a u) (s : Represents y b v) (w : Represents y c h) :
    Represents y (changeF a b c) (change u v h (theta (h*v))) := by
  simpa only [Nat.cast_one] using ((n y 1).subR x).plusR (w.mulR (remR x s w))

theorem corrR (x : Represents y a u) (s : Represents y b v) (w : Represents y c h)
    (i : Represents y d m) (j : Represents y e E) (k : Represents y f t) :
    Represents y (corrF a b c d e f) (correction u v h m E t (theta (h*(1/2+u*t)))) := by
  have D := (number y 1 2).plusR (x.mulR k)
  have K := changeR (x.mulR j) D w
  have L := remR (x.mulR j) D w
  have R := D.mulR K
  have proof := ((i.mulR (s.mulR s)).mulR x).mulR
    (((((n y 2).negR.mulR D).mulR L).subR (((n y 2).mulR D).mulR K)).plusR
      (((n y 1).plusR w).mulR (R.mulR R)))
  simpa only [correction,sq,Int.cast_one,Nat.cast_one,Nat.cast_ofNat] using proof
end Represents

def coords (p : Frame) : Vec ℝ := ![p.u,p.w,p.H,p.L,p.K,p.r]
def slopes (p : Frame) : Vec ℝ :=
  ![p.du/p.V,p.dw/p.V,(p.x*p.R*p.H-p.F^2*p.drop)/p.V,
    p.x*p.dL/p.V,p.x*p.dK/p.V,p.r*p.drift/p.V]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem field_sound {p : Frame} (hn : 0 < p.n) (hv : 0 < p.s.v) {z : Args}
    {v : Form} {Y : Vec Form} (rv : Represents z v p.s.v)
    (rY : ∀ i, Represents z (Y i) (coords p i)) :
    let e := field v Y
    Represents z e.V p.V ∧ Represents z e.step (p.h*p.V) ∧
    Represents z e.drop p.drop ∧ ∀ i, Represents z (e.slope i) (slopes p i) := by
  obtain ⟨ra,rb,rc,rq,rp⟩ := recover p
  have hu : Represents z (Y 0) p.u := rY 0
  have hw : Represents z (Y 1) p.w := rY 1
  have hH : Represents z (Y 2) p.H := rY 2
  have hL : Represents z (Y 3) p.L := rY 3
  have hK : Represents z (Y 4) p.K := rY 4
  have hr : Represents z (Y 5) p.r := rY 5
  have hx := rv.invR.eq
    (p.x) (by rw [Frame.x,one_div])
  have ha := (hx.mulR hx).eq
    (p.a) (by rw [Frame.a,sq])
  have hh := ((hr.mulR hr).mulR (ha.mulR ha)).eq
    (p.h) (by rw [h_eq hn hv]; ring)

  -- Recover the hidden activations and the three scaled errors from the slab coordinates.
  have hQ := ((((Represents.number z 36 1).subR hL).subR ((Represents.number z 2 1).mulR hK)).mulR
      (Represents.number z 4 81)).eq
    (p.Q) (by rw [rq]; ring)
  have hP := (hK.plusR ((Represents.number z 45 8).mulR hQ)).eq
    (p.P) (by rw [rp]; ring)
  have hG := ((((ha.mulR ha).mulR hP).mulR (hQ.mulR hQ)).divR ((((Represents.number z 1 1).subR (ha.mulR
      hP)).mulR (((Represents.number z 1 1).subR (ha.mulR hQ)).mulR ((Represents.number z 1 1).subR (ha.mulR
      hQ)))).plusR ((((ha.mulR ha).mulR ha).mulR hP).mulR (hQ.mulR hQ)))).eq
    (p.G) (by rw [third hv]; ring)
  have hA := (((hu.plusR ((Represents.number z 1 5).mulR hH)).subR ((Represents.number z 7 25).mulR
      (hw.plusR ((Represents.number z 59 200).mulR hH)))).mulR (Represents.number z 625 597)).eq
    (p.A) (by rw [ra]; ring)
  have hB := ((hw.plusR ((Represents.number z 59 200).mulR hH)).subR ((Represents.number z 4 25).mulR hA)).eq
    (p.B) (by rw [rb]; ring)
  have hC := ((hH.subR hA).subR ((Represents.number z 2 1).mulR hB)).eq
    (p.C) (by rw [rc]; norm_num)
  have hm0 := ((Represents.number z 2 1).plusR (ha.mulR hA)).eq
    (row p.n p.s.x) (by rw [row_eq hv p.s.x (2)]; unfold Frame.A; ring)
  have hm1 := ((Represents.number z 9 2).plusR (ha.mulR hB)).eq
    (row p.n p.s.y) (by rw [row_eq hv p.s.y (9/2)]; unfold Frame.B; ring)
  have hm2 := ((Represents.number z 11 2).plusR (ha.mulR hC)).eq
    (row p.n p.s.z) (by rw [row_eq hv p.s.z (11/2)]; unfold Frame.C; ring)
  have he := (hr.mulR ((Represents.number z 2 1).mulR hm0).sqrtR).eq
    (p.E p.s.x) (by unfold E; norm_num)
  have hf := (hr.mulR ((Represents.number z 2 1).mulR hm1).sqrtR).eq
    (p.E p.s.y) (by unfold E; norm_num)
  have hg := (hr.mulR ((Represents.number z 2 1).mulR hm2).sqrtR).eq
    (p.E p.s.z) (by unfold E; norm_num)
  have hb0 := (hA.subR (he.mulR hm0)).eq
    (p.b0) (by rw [Frame.b0])
  have hb1 := (hB.subR (hf.mulR hm1)).eq
    (p.b1) (by rw [Frame.b1])
  have hb2 := (hC.subR (hg.mulR hm2)).eq
    (p.b2) (by rw [Frame.b2])
  have hc0 := ((Represents.number z 2 1).plusR (ha.mulR hb0)).eq
    (p.c0) (by rw [Frame.c0]; ring)
  have hc1 := ((Represents.number z 9 2).plusR (ha.mulR hb1)).eq
    (p.c1) (by rw [Frame.c1]; ring)
  have hc2 := ((Represents.number z 11 2).plusR (ha.mulR hb2)).eq
    (p.c2) (by rw [Frame.c2]; ring)

  -- Form the scaled readout, bias and weight increments from the three masses.
  have hl := (((hP.mulR hc0).plusR (((Represents.number z 2 1).mulR hQ).mulR hc1)).subR (hG.mulR hc2)).eq
    (p.ell) (by rw [Frame.ell]; ring)
  have hV := ((Represents.number z 2 1).plusR (ha.mulR (hb0.subR hl))).eq
    (p.V) (by rw [Frame.V]; ring)
  have hj := ((hP.mulR ((Represents.number z 1 1).subR (ha.mulR hP))).mulR hc0).eq
    (p.j) (by rw [Frame.j]; ring)
  have hk := ((hQ.mulR ((Represents.number z 1 1).subR (ha.mulR hQ))).mulR hc1).eq
    (p.k) (by rw [Frame.k]; ring)
  have hm := ((hG.mulR ((Represents.number z 1 1).subR (ha.mulR hG))).mulR hc2).eq
    (p.m) (by rw [Frame.m]; ring)
  have hp := ((hj.subR ((Represents.number z 2 1).mulR hk)).plusR hm).eq
    (p.db) (by rw [Frame.db]; ring)
  have hq := ((((Represents.number z 3 1).mulR hk).subR hj).subR ((Represents.number z 2 1).mulR hm)).eq
    (p.dq) (by rw [Frame.dq]; ring)
  have hF := ((Represents.number z 1 1).plusR ((hh.mulR hx).mulR hV)).eq
    (p.F) (by rw [Frame.F]; ring)
  have hR := (((Represents.number z 2 1).mulR hV).plusR ((hh.mulR hx).mulR (hV.mulR hV))).eq
    (p.R) (by rw [Frame.R]; ring)

  -- Propagate the exact sigmoid changes into the three signed logits.
  have hz0 := (hp.mulR (Represents.changeR (ha.mulR hP) (hx.mulR hp) hh)).eq
    (p.z0) (by unfold z0 zeta; norm_num)
  have hz1 := (hq.mulR (Represents.changeR (ha.mulR hQ) (hx.mulR hq) hh)).eq
    (p.z1) (by unfold z1 zeta; norm_num)
  have hz2 := ((hp.plusR ((Represents.number z 2 1).mulR hq)).mulR (Represents.changeR (ha.mulR hG) (hx.mulR
      (hp.plusR ((Represents.number z 2 1).mulR hq))) hh)).eq
    (p.z2) (by unfold z2 zeta; norm_num)
  have ht0 := ((((((Represents.number z 2 1).mulR hb0).subR ((Represents.number z 2 1).mulR hb1)).plusR
      hb2).subR hl).subR (hP.mulR (hV.subR (hF.mulR hz0)))).eq
    (p.t0) (by rw [Frame.t0]; ring)
  have ht1 := (((hb0.negR.plusR ((Represents.number z 3 1).mulR hb1)).subR ((Represents.number z 2 1).mulR
      hb2)).subR (hQ.mulR (hV.subR (hF.mulR hz1)))).eq
    (p.t1) (by rw [Frame.t1]; ring)
  have ht2 := (((hb0.subR ((Represents.number z 4 1).mulR hb1)).plusR ((Represents.number z 3 1).mulR
      hb2)).plusR (hG.mulR (hV.subR (hF.mulR hz2)))).eq
    (p.t2) (by rw [Frame.t2]; ring)
  have hda := (Represents.corrR ha hr hh hm0 he ht0).eq
    (p.corr p.s.x p.t0) (by rfl)
  have hdb := (Represents.corrR ha hr hh hm1 hf ht1).eq
    (p.corr p.s.y p.t1) (by rfl)
  have hdc := (Represents.corrR ha hr hh hm2 hg ht2).eq
    (p.corr p.s.z p.t2) (by rfl)

  -- Collect the shared terms before bounding the drop. Enclosing the three row
  -- changes independently here would discard their cancellation.
  have hforcing := ((((((Represents.number z 2 1).mulR (((he.mulR hm0).plusR
      (((Represents.number z 2 1).mulR hf).mulR hm1)).plusR (hg.mulR hm2))).plusR
      ((Represents.number z 4 1).mulR (hl.plusR (hP.mulR (hV.subR (hF.mulR hz0)))))).plusR
      (((Represents.number z 18 1).mulR hQ).mulR (hV.subR (hF.mulR hz1)))).subR
      (((Represents.number z 11 1).mulR hG).mulR (hV.subR (hF.mulR hz2)))).subR
      (((Represents.number z 2 1).mulR ha).mulR (((hb0.mulR ht0).plusR (((Represents.number z 2 1).mulR
      hb1).mulR ht1)).plusR (hb2.mulR ht2)))).eq
    (p.forcing) (by rw [Frame.forcing]; ring)
  have hdrop := ((hH.subR hforcing).subR ((hda.plusR ((Represents.number z 2 1).mulR hdb)).plusR hdc)).eq
    (p.drop) (by rw [drop_eq hv]; ring)

  -- The last six fields are changes per unit readout advance.
  have hDA := (hda.plusR (hm0.mulR (he.subR (((Represents.number z 2 1).mulR ((Represents.number z 1 1).subR
      (ha.mulR he))).mulR ht0)))).eq
    (p.dA) (by unfold dA phiAt phi corr; norm_num)
  have hDB := (hdb.plusR (hm1.mulR (hf.subR (((Represents.number z 2 1).mulR ((Represents.number z 1 1).subR
      (ha.mulR hf))).mulR ht1)))).eq
    (p.dB) (by unfold dB phiAt phi corr; norm_num)
  have hdP := (hP.mulR (hR.subR ((hF.mulR hF).mulR hz0))).eq
    (p.dP) (by rw [Frame.dP]; ring)
  have hdQ := (hQ.mulR (hR.subR ((hF.mulR hF).mulR hz1))).eq
    (p.dQ) (by rw [Frame.dQ]; ring)
  have hdr := (((hx.mulR hR).subR ((Represents.number z 1 1).plusR ((Represents.number z 1 1).plusR
      hh).sqrtR).invR).divR ((Represents.number z 1 1).plusR hh).sqrtR).eq
    (p.drift) (by unfold drift; norm_num)
  have hdu := (((hF.mulR hF).mulR ((hDA.plusR ((Represents.number z 7 25).mulR hDB)).subR
      ((Represents.number z 1 5).mulR hdrop.negR))).plusR ((hx.mulR hR).mulR hu)).eq
    (p.du) (by rw [Frame.du,mix]; ring)
  have hdw := (((hF.mulR hF).mulR ((hDB.plusR ((Represents.number z 4 25).mulR hDA)).subR
      ((Represents.number z 59 200).mulR hdrop.negR))).plusR ((hx.mulR hR).mulR hw)).eq
    (p.dw) (by rw [Frame.dw,mix']; ring)
  have hdH := (((hx.mulR hR).mulR hH).subR ((hF.mulR hF).mulR hdrop)).eq
    (p.x*p.R*p.H-p.F^2*p.drop) (by ring)
  have hdL := (((Represents.number z 2 1).negR.mulR hdP).subR ((Represents.number z 9 1).mulR hdQ)).eq
    (p.dL) (by rw [Frame.dL]; ring)
  have hdK := (hdP.subR ((Represents.number z 45 8).mulR hdQ)).eq
    (p.dK) (by rw [Frame.dK]; ring)
  refine ⟨hV,hh.mulR hV,hdrop,?_⟩
  intro i
  fin_cases i
  · exact hdu.divR hV
  · exact hdw.divR hV
  · exact hdH.divR hV
  · exact (hx.mulR hdL).divR hV
  · exact (hx.mulR hdK).divR hV
  · exact (hr.mulR hdr).divR hV

end
end GeneralizedIntervalArithmetic.XorBridge
