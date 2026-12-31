import XorRowChange

namespace GeneralizedIntervalArithmetic.XorResponse
open XorDrift XorRows XorMargins XorRowChange XorForcing XorLag XorHidden XorTightRate XorScaled
open Filter Topology
noncomputable section

theorem rate_top : Tendsto rate atTop atTop := vt.atTop_mul_atTop₀ Wt

/-- Replace f by a sequence g whose scaled first difference is known.
Only the value of the approximation error is controlled. Taking a
difference of an unspecified little-o term would be invalid. -/
def Response (f : SeqR) (a b : ℝ) : Prop :=
  ∃ g : SeqR, Lim g a ∧ Lim (fun n => rate n*(f n-g n)) 0 ∧
    Lim (fun n => rate n*D g n) (-4*b)

namespace Response
variable {f g : SeqR} {a b c d : ℝ}

theorem direct (h : Lim f a) (k : Lim (fun n => rate n*D f n) (-4*b)) : Response f a b :=
  ⟨f,h,by simp [Lim],k⟩

theorem fixed (a : ℝ) : Response (fun _ => a) a 0 :=
  direct (const _) (by simp [D,Lim])

theorem map (h : Response f a b) (ha : a = c) (hb : b = d) (e : ∀ n, f n = g n) :
    Response g c d := by rwa [← ha,← hb,← funext e]

theorem approx (h : Response f a b) (e : Lim (fun n => rate n*(g n-f n)) 0) :
    Response g a b := by
  obtain ⟨p,hp,he,hd⟩ := h
  exact ⟨p,hp,adjust (e.add he) (by ring) fun n => by ring,hd⟩

theorem add (h : Response f a b) (k : Response g c d) :
    Response (fun n => f n+g n) (a+c) (b+d) := by
  obtain ⟨p,hp,he,hd⟩ := h
  obtain ⟨q,hq,ke,kd⟩ := k
  exact ⟨_,hp.add hq,adjust (he.add ke) (by ring) fun n => by ring,
    adjust (hd.add kd) (by ring) fun n => by simp only [D]; ring⟩

theorem sub (h : Response f a b) (k : Response g c d) :
    Response (fun n => f n-g n) (a-c) (b-d) := by
  obtain ⟨p,hp,he,hd⟩ := h
  obtain ⟨q,hq,ke,kd⟩ := k
  exact ⟨_,hp.sub hq,adjust (he.sub ke) (by ring) fun n => by ring,
    adjust (hd.sub kd) (by ring) fun n => by simp only [D]; ring⟩

theorem mul (h : Response f a b) (k : Response g c d) :
    Response (fun n => f n*g n) (a*c) (b*c+a*d) := by
  obtain ⟨p,hp,he,hd⟩ := h
  obtain ⟨q,hq,ke,kd⟩ := k
  have hg : Lim g c := adjust ((Jet.zero ke rate_top).base.add hq) (by ring) fun n => by ring
  have pn : Lim (fun n => p (n+1)) a := hp.comp (tendsto_add_atTop_nat 1)
  exact ⟨_,hp.mul hq,adjust ((he.mul hg).add (hp.mul ke)) (by ring) fun n => by ring,
    adjust ((hd.mul hq).add (pn.mul kd)) (by ring) fun n => by simp only [D]; ring⟩

theorem smul (h : Response f a b) (x : ℝ) :
    Response (fun n => x*f n) (x*a) (x*b) :=
  ((fixed x).mul h).map rfl (by ring) fun _ => rfl

end Response

private theorem baseRow {p a : SeqR} {c : ℝ} (h : Row p a c) (d : Flat p a c) :
    Response a c 0 := by
  refine ⟨m p,h.val,?_,by simpa using d.change⟩
  exact adjust (slow_error h.gap.term) rfl fun n => by ring

private theorem Ar : Response A 2 0 := baseRow rx first
private theorem Br : Response B (9/2) 0 := baseRow ry mixed
private theorem Cr : Response C (11/2) 0 := baseRow rz last

private theorem gate {r d : SeqR} {a c : ℝ} (h : Jet V r 0 a)
    (q : Lim (fun n => v n*(time n*d n)) c) (st : Step r d) :
    Lim (fun n => rate n*D r n) 0 := by
  have k := fac_expansion h (slow_delta q).2 st
  refine adjust (((h.term.div_atTop ltTop).mul k.base).mul q).neg (by ring) fun n => ?_
  unfold D rate W
  rw [st n]
  ring

private theorem ur : Response u 0 0 :=
  .direct uj.base (by simpa using gate uj bl su)
private theorem fr : Response f 0 0 :=
  .direct fj.base (by simpa using gate fj ul sf)
private theorem gr : Response g 0 0 :=
  .direct gj.base (by simpa using gate gj gl sg)

private theorem vr : Response (D v) 2 0 :=
  (((((Response.fixed 1).sub ur).mul Ar).sub ((fr.smul 2).mul Br)).add (gr.mul Cr)).map
    (by norm_num) (by norm_num) fun n => (dv_eq n).symm

-- v D(v²r) = v²r Dv + (v'/v) move. The constant terms cancel for
-- the two leading gates. Their next coefficients determine the sign.
private theorem scaled {r d : SeqR} {a b c e : ℝ}
    (h : Jet V r 0 a) (p : Jet W (fun n => V n*r n) a b)
    (q : Jet W (fun n => v n*(time n*d n)) c e) (st : Step r d)
    (h₀ : a*2+a*(2-c) = 0) (h₁ : b*2+(b*(2-c)-a*e) = -4*b) :
    Response (fun n => V n*r n) a b := by
  have step : Jet W (fun n => v (n+1)/v n) 1 0 := by
    have l : Jet V (fun n => v (n+1)/v n) 1 0 := by
      have h' := ((small_step vl).div_atTop vt).add_const 1
      rw [zero_add] at h'
      constructor
      · refine h'.congr' ?_
        filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
        rw [sub_div,div_self hn.ne',sub_add_cancel]
      · refine (negligible vl 1).congr' ?_
        filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
        unfold V
        field_simp
        ring
    exact l.coarse
  have l := (p.mul vj.coarse).add (step.mul (moved h p q st))
  have k := l.term
  rw [one_mul,h₀,show b*2+a*0+(0*(a*(2-c))+1*(b*(2-c)-a*e)) = -4*b by linarith] at k
  apply Response.direct p.base
  refine k.congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
  rw [← move_eq st]
  simp only [V,D,rate]
  field_simp
  ring

private theorem Pr : Response P 10 (-46040/729) :=
  scaled uj pj bj su (by norm_num) (by norm_num)
private theorem Qr : Response Q (16/9) (-73664/6561) :=
  scaled fj qj dj sf (by norm_num) (by norm_num)
private theorem Gr : Response G 0 0 := by
  have h : Jet W (fun n => v n*(time n*dg n)) 12 (3*(-18416/729)) := by
    refine (bj.add (dj.smul 2)).map (by norm_num) (by norm_num) fun n => ?_
    unfold dg; ring
  exact scaled gj Gsmall.coarse h sg (by norm_num) (by norm_num)

private theorem hr : Response H 20 (-92080/729) :=
  ((Pr.mul ((Response.fixed 1).sub ur)).mul Ar).map (by norm_num) (by norm_num) fun _ => rfl
private theorem ir : Response I 8 (-36832/729) :=
  ((Qr.mul ((Response.fixed 1).sub fr)).mul Br).map (by norm_num) (by norm_num) fun _ => rfl
private theorem jr : Response J 0 0 :=
  ((Gr.mul ((Response.fixed 1).sub gr)).mul Cr).map (by norm_num) (by norm_num) fun _ => rfl

private theorem br : Response (fun n => v n*(time n*db n)) 4 (-18416/729) :=
  ((hr.sub (ir.smul 2)).add jr).map (by norm_num) (by norm_num) fun n => (db_eq n).symm
private theorem dr : Response (fun n => v n*(time n*du n)) 4 (-18416/729) :=
  (((ir.smul 3).sub hr).sub (jr.smul 2)).map (by norm_num) (by norm_num) fun n => (du_eq n).symm

private theorem motion {r d : SeqR} {a b c e : ℝ} (h : Jet V r 0 a)
    (p : Response (fun n => V n*r n) a b) (q : Lim (fun n => v n*(time n*d n)) c)
    (k : Response (fun n => v n*(time n*d n)) c e) (st : Step r d) :
    Response (move r d) (a*(2-c)) (b*(2-c)-a*e) := by
  obtain ⟨td,sd⟩ := slow_delta q
  have hd : Jet Z d 0 0 := by
    apply Jet.zero _ Zt
    refine adjust ((poly 4).mul td) (by ring) fun n => ?_
    have := time_pos n
    unfold Z V
    field_simp
    ring
  have he : Lim (fun n => rate n * (phi (-d n)-1)) 0 := by
    apply phi_small (by simpa using sd.base.neg)
    exact adjust (slow_error hd.term).neg (by ring) fun n => by ring
  have f : Response (fac r d) 1 0 := by
    have j := gate h q st
    have rr : Response r 0 0 := .direct h.base (by simpa using j)
    refine (((Response.fixed 1).sub rr).map (by norm_num) (by norm_num) fun _ => rfl).approx ?_
    have u : Lim (fun n => r (n+1)) 0 := h.base.comp (tendsto_add_atTop_nat 1)
    have l := (((const 1).sub u).mul he).sub (j.div_atTop time_top)
    norm_num at l
    refine l.congr' (Eventually.of_forall fun n => ?_)
    have := time_pos n
    unfold fac D
    field_simp
    ring
  have t : Response (fun n => v n*(time n*d n)+(v (n+1)-v n)*(time n*d n)) c e := by
    refine k.approx (slow_error (c := 0) ?_)
    refine adjust ((diff_small vl).mul td) (by ring) fun n => ?_
    ring
  exact (p.mul (vr.sub (f.mul t))).map (by ring) (by ring) fun _ => rfl

private theorem xr : Response X (-16) (-36832/243) := by
  have h := ((Pr.mul Ar).add ((Qr.smul 2).mul Br)).sub (Gr.mul Cr)
  refine (((Response.fixed 0).sub h).sub (motion uj Pr bl br su)).map
    (by norm_num) (by norm_num) fun n => ?_
  unfold X lossV
  ring
private theorem yr : Response Y (32/9) (-147328/2187) :=
  ((Response.fixed 0).sub (motion fj Qr ul dr sf)).map
    (by norm_num) (by norm_num) fun n => by unfold Y; ring
private theorem tr : Response T 0 0 := by
  have h : Response (fun n => v n*(time n*dg n)) 12 (3*(-18416/729)) := by
    refine (br.add (dr.smul 2)).map (by norm_num) (by norm_num) fun n => ?_
    unfold dg; ring
  exact (motion gj Gr gl h sg).map (by ring) (by ring) fun _ => rfl

/-- For the scaled batch equation there is a forcing approximation
with controlled value error and a signed first difference. -/
theorem batch : Response (fun n => V n*(D excess n+excess n)) 0 (147328/81) := by
  have r : Response (fun n => -4*X n-18*Y n-11*T n) 0 (147328/81) :=
    (((xr.smul (-4)).sub (yr.smul 18)).sub (tr.smul 11)).map
      (by norm_num) (by norm_num) fun _ => rfl
  refine r.approx ?_
  have h := (first.remainder.add (mixed.remainder.const_mul 2)).add last.remainder
  refine adjust h (by ring) fun n => ?_
  have ed : D excess n = D (m x) n+2*D (m y) n+D (m z) n := by
    simp only [D,excess]; ring
  rw [ed]
  unfold excess error residual
  linear_combination 4 * rate n * dx n + 18 * rate n * dy n + 11 * rate n * dz n

end
end GeneralizedIntervalArithmetic.XorResponse
