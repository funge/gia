import XorTailErrors

namespace GeneralizedIntervalArithmetic.XorTail.Frame
open Series XorOrbit
noncomputable section

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

-- The range of x is fixed throughout. Each call to Fits.rewrite identifies the
-- exact expression and the coefficients of 1, x, x², x³ by polynomial identities.
-- Only the enclosure of the fourth-order remainder needs numerical bounds.
theorem certify {p : Frame} (r : Region p) : Estimates p := by
  have hn : 0 < p.n := by linarith [r.time]
  have hv : 0 < p.s.v := by linarith [r.large]
  have sm := tiny r
  have xp := sm.pos
  have hx : In X p.x := enclose (by norm_num; exact ⟨xp.le,sm.small⟩)
  have lp : 0 < p.L := lt_of_lt_of_le (by positivity) r.lower
  have yr : 0 ≤ p.y ∧ p.y ≤ 6 := ⟨by unfold y; positivity,r.upper⟩
  have tr : 0 ≤ p.t ∧ p.t ≤ 66 := by
    have e := r.window
    unfold XorPeak.Window at e
    have a : 0 < p.H := by linarith [e.1,sq_nonneg p.x,mul_pos xp lp]
    refine ⟨by unfold t; positivity,?_⟩
    unfold t
    have z := r.upper
    unfold y at z
    linarith [mul_le_mul_of_nonneg_left e.2 hv.le]
  have x := idX hx
  have U := constant hx (show In (range (-4) 12) p.U from enclose (by norm_num; exact r.fastU))
  have W := constant hx (show In (range (-1) 1) p.W from enclose (by norm_num; exact r.fastW))
  have t := constant hx (show In (range (0) 66) p.t from enclose (by norm_num; exact tr))
  have y := constant hx (show In (range (0) 6) p.y from enclose (by norm_num; exact yr))
  have k := constant hx (show In (range (0) 90) p.kappa from enclose (by norm_num; exact r.hidden))

  -- Invert the changes of coordinates. G and h enter only in the remainder.
  have a := (x.mul x).rewrite
    (Z := p.a) (A := 0) (B := 0) (C := 1) (D := 0)
    (by rw [Frame.a,sq]) (by ring) (by ring) (by ring) (by ring)
  have P := (((rat hx 10 1).add ((rat hx (-1) 1).mul (((x.mul y).mul (rat hx 5 1)).mul (rat hx 1 18)))).add
      (((a.mul k).mul (rat hx 4 1)).mul (rat hx 1 9))).rewrite
    (Z := p.P) (A := 10) (B := -5/18*p.y) (C := 4/9*p.kappa) (D := 0)
    (by rw [← (normalize hv).2.2.1,Frame.a,← (normalize hv).2.2.2.2.1]; unfold Frame.L Frame.K; ring) (by ring) (by ring) (by ring) (by ring)
  have Q := ((((rat hx 16 1).mul (rat hx 1 9)).add ((rat hx (-1) 1).mul (((x.mul y).mul (rat hx 4 1)).mul
      (rat hx 1 81)))).add ((rat hx (-1) 1).mul (((a.mul k).mul (rat hx 8 1)).mul (rat hx 1 81)))).rewrite
    (Z := p.Q) (A := 16/9) (B := -4/81*p.y) (C := -8/81*p.kappa) (D := 0)
    (by rw [← (normalize hv).2.2.1,Frame.a,← (normalize hv).2.2.2.2.1]; unfold Frame.L Frame.K; ring) (by ring) (by ring) (by ring) (by ring)
  have Pb := P.bound (0) 11 (by decide +kernel)
  norm_num at Pb
  have Qb := Q.bound (0) 2 (by decide +kernel)
  norm_num at Qb
  have G := remainder hx xp 100 (fourthG sm hv Pb Qb)
  have h := remainder hx xp 1 (show |p.h| ≤ (1:ℕ)*p.x^4 by rw [abs_of_pos sm.h]; norm_num; linarith [sm.size.1,pow_pos xp 4])
  obtain ⟨nu,nw,ny,nt,nk,_⟩ := normalize hv
  obtain ⟨ra,rb,rc,_⟩ := recover p
  have A := (((rat hx 80 1).mul (rat hx 1 9)).add (((((x.mul U).add ((x.mul t).mul (rat hx 1 5))).add
      ((rat hx (-1) 1).mul (((rat hx 7 1).mul ((x.mul W).add (((x.mul t).mul (rat hx 59 1)).mul
      (rat hx 1 200)))).mul (rat hx 1 25)))).mul (rat hx 625 1)).mul (rat hx 1 597))).rewrite
    (Z := p.A) (A := 80/9) (B := 625/597*p.U+587/4776*p.t-175/597*p.W) (C := 0) (D := 0)
    (by rw [ra,nu,nw,nt]; unfold u0 w0 mix mix'; ring) (by ring) (by ring) (by ring) (by ring)
  have B := ((((((rat hx (-1) 1).mul (rat hx 16 1)).mul (rat hx 1 9)).add (x.mul W)).add (((x.mul t).mul
      (rat hx 59 1)).mul (rat hx 1 200))).add ((rat hx (-1) 1).mul (((rat hx 4 1).mul (A.add
      ((rat hx (-1) 1).mul ((rat hx 80 1).mul (rat hx 1 9))))).mul (rat hx 1 25)))).rewrite
    (Z := p.B) (A := -16/9) (B := 625/597*p.W+1315/4776*p.t-100/597*p.U) (C := 0) (D := 0)
    (by rw [rb,nw,nt]; unfold w0 mix'; ring) (by ring) (by ring) (by ring) (by ring)
  have C := (((x.mul t).add ((rat hx (-1) 1).mul A)).add ((rat hx (-1) 1).mul ((rat hx 2 1).mul B))).rewrite
    (Z := p.C) (A := -16/3) (B := 1559/4776*p.t-425/597*p.U-1075/597*p.W) (C := 0) (D := 0)
    (by rw [rc,nt]; ring) (by ring) (by ring) (by ring) (by ring)

  -- Scale each row around its own limiting loss. The two middle rows coincide.
  have m0 := ((rat hx 2 1).add (a.mul A)).rewrite
    (Z := row p.n p.s.x) (A := 2) (B := 0) (C := 80/9) (D := 625/597*p.U+587/4776*p.t-175/597*p.W)
    (by rw [row_eq hv p.s.x (2)]; unfold Frame.A; ring) (by ring) (by ring) (by ring) (by ring)
  have m0b := m0.bound (0) 6 (by decide +kernel)
  norm_num at m0b
  have E0 := remainder hx xp 4 (fourthE sm m0b.2)
  have b0 := (A.add ((rat hx (-1) 1).mul (E0.mul m0))).rewrite
    (Z := p.b0) (A := 80/9) (B := 625/597*p.U+587/4776*p.t-175/597*p.W) (C := 0) (D := 0)
    (by rw [Frame.b0]; ring) (by ring) (by ring) (by ring) (by ring)
  have c0 := ((rat hx 2 1).add (a.mul b0)).rewrite
    (Z := p.c0) (A := 2) (B := 0) (C := 80/9) (D := 625/597*p.U+587/4776*p.t-175/597*p.W)
    (by rw [Frame.c0]; ring) (by ring) (by ring) (by ring) (by ring)
  have m1 := (((rat hx 9 1).mul (rat hx 1 2)).add (a.mul B)).rewrite
    (Z := row p.n p.s.y) (A := 9/2) (B := 0) (C := -16/9) (D := 625/597*p.W+1315/4776*p.t-100/597*p.U)
    (by rw [row_eq hv p.s.y (9/2)]; unfold Frame.B; ring) (by ring) (by ring) (by ring) (by ring)
  have m1b := m1.bound (0) 6 (by decide +kernel)
  norm_num at m1b
  have E1 := remainder hx xp 4 (fourthE sm m1b.2)
  have b1 := (B.add ((rat hx (-1) 1).mul (E1.mul m1))).rewrite
    (Z := p.b1) (A := -16/9) (B := 625/597*p.W+1315/4776*p.t-100/597*p.U) (C := 0) (D := 0)
    (by rw [Frame.b1]; ring) (by ring) (by ring) (by ring) (by ring)
  have c1 := (((rat hx 9 1).mul (rat hx 1 2)).add (a.mul b1)).rewrite
    (Z := p.c1) (A := 9/2) (B := 0) (C := -16/9) (D := 625/597*p.W+1315/4776*p.t-100/597*p.U)
    (by rw [Frame.c1]; ring) (by ring) (by ring) (by ring) (by ring)
  have m2 := (((rat hx 11 1).mul (rat hx 1 2)).add (a.mul C)).rewrite
    (Z := row p.n p.s.z) (A := 11/2) (B := 0) (C := -16/3) (D := 1559/4776*p.t-425/597*p.U-1075/597*p.W)
    (by rw [row_eq hv p.s.z (11/2)]; unfold Frame.C; ring) (by ring) (by ring) (by ring) (by ring)
  have m2b := m2.bound (0) 6 (by decide +kernel)
  norm_num at m2b
  have E2 := remainder hx xp 4 (fourthE sm m2b.2)
  have b2 := (C.add ((rat hx (-1) 1).mul (E2.mul m2))).rewrite
    (Z := p.b2) (A := -16/3) (B := 1559/4776*p.t-425/597*p.U-1075/597*p.W) (C := 0) (D := 0)
    (by rw [Frame.b2]; ring) (by ring) (by ring) (by ring) (by ring)
  have c2 := (((rat hx 11 1).mul (rat hx 1 2)).add (a.mul b2)).rewrite
    (Z := p.c2) (A := 11/2) (B := 0) (C := -16/3) (D := 1559/4776*p.t-425/597*p.U-1075/597*p.W)
    (by rw [Frame.c2]; ring) (by ring) (by ring) (by ring) (by ring)

  -- Readout and hidden updates. Certify V separately since it controls the step size.
  have ell := (((P.mul c0).add (((rat hx 2 1).mul Q).mul c1)).add ((rat hx (-1) 1).mul (G.mul c2))).rewrite
    (Z := p.ell) (A := 36) (B := -1*p.y)
    (C := 6688/81) (D := 53050/5373*p.U+47455/21492*p.t+4250/5373*p.W-1672/729*p.y)
    (by rw [Frame.ell]; ring) (by ring) (by ring) (by ring) (by ring)
  have V := ((rat hx 2 1).add (a.mul (b0.add ((rat hx (-1) 1).mul ell)))).rewrite
    (Z := p.V) (A := 2) (B := 0) (C := -244/9) (D := 625/597*p.U+587/4776*p.t-175/597*p.W+1*p.y)
    (by rw [Frame.V]; ring) (by ring) (by ring) (by ring) (by ring)
  have Vb := inside V.total 1998 2002 1000 (by decide) (by decide +kernel)
  norm_num at Vb
  have j := ((P.mul ((rat hx 1 1).add ((rat hx (-1) 1).mul (a.mul P)))).mul c0).rewrite
    (Z := p.j) (A := 20) (B := -5/9*p.y)
    (C := -1000/9+8/9*p.kappa) (D := 6250/597*p.U+2935/2388*p.t-1750/597*p.W+700/81*p.y)
    (by rw [Frame.j]; ring) (by ring) (by ring) (by ring) (by ring)
  have k := ((Q.mul ((rat hx 1 1).add ((rat hx (-1) 1).mul (a.mul Q)))).mul c1).rewrite
    (Z := p.k) (A := 8) (B := -2/9*p.y)
    (C := -1408/81-4/9*p.kappa) (D := 10000/5373*p.W+2630/5373*p.t-1600/5373*p.U+640/729*p.y)
    (by rw [Frame.k]; ring) (by ring) (by ring) (by ring) (by ring)
  have m := ((G.mul ((rat hx 1 1).add ((rat hx (-1) 1).mul (a.mul G)))).mul c2).rewrite
    (Z := p.m) (A := 0) (B := 0) (C := 0) (D := 0)
    (by rw [Frame.m]; ring) (by ring) (by ring) (by ring) (by ring)
  have db := ((j.add ((rat hx (-1) 1).mul ((rat hx 2 1).mul k))).add m).rewrite
    (Z := p.db) (A := 4) (B := -1/9*p.y)
    (C := -6184/81+16/9*p.kappa) (D := 59450/5373*p.U+5375/21492*p.t-35750/5373*p.W+5020/729*p.y)
    (by rw [Frame.db]; ring) (by ring) (by ring) (by ring) (by ring)
  have dq := ((((rat hx 3 1).mul k).add ((rat hx (-1) 1).mul j)).add ((rat hx (-1) 1).mul ((rat hx 2 1).mul
      m))).rewrite
    (Z := p.dq) (A := 4) (B := -1/9*p.y)
    (C := 1592/27-20/9*p.kappa) (D := 15250/1791*p.W+1715/7164*p.t-20350/1791*p.U-1460/243*p.y)
    (by rw [Frame.dq]; ring) (by ring) (by ring) (by ring) (by ring)
  have F := ((rat hx 1 1).add ((h.mul x).mul V)).rewrite
    (Z := p.F) (A := 1) (B := 0) (C := 0) (D := 0)
    (by rw [Frame.F]; ring) (by ring) (by ring) (by ring) (by ring)
  have R := (((rat hx 2 1).mul V).add (((h.mul x).mul V).mul V)).rewrite
    (Z := p.R) (A := 4) (B := 0) (C := -488/9) (D := 1250/597*p.U+587/2388*p.t-350/597*p.W+2*p.y)
    (by rw [Frame.R]; ring) (by ring) (by ring) (by ring) (by ring)
  have last := (db.add ((rat hx 2 1).mul dq)).rewrite
    (Z := p.db+2*p.dq) (A := 12) (B := -1/3*p.y)
    (C := 3368/81-8/3*p.kappa) (D := -62650/5373*p.U+15665/21492*p.t+55750/5373*p.W-3740/729*p.y)
    (by ring) (by ring) (by ring) (by ring) (by ring)

  -- Enclose the three hidden sigmoid corrections using the small-argument bounds.
  have dbb := db.bound (-100) 100 (by decide +kernel)
  norm_num at dbb
  have e0 : p.a*p.P ∈ Set.Icc (0:ℝ) 1 := by rw [← sub_sub_cancel 1 (p.a*p.P),← ap hv]; obtain ⟨l,u⟩ := LogisticModelInference.sigmoid_range p.s.b; change 0 < p.s.a at l; change p.s.a < 1 at u; exact ⟨by linarith,by linarith⟩
  have rr0 := remainder hx xp 1 (hiddenResidue sm e0 (show |p.db| ≤ 100 by rw [abs_le]; exact dbb))
  have z0 := (db.mul (((rat hx 1 1).add ((rat hx (-1) 1).mul (a.mul P))).add rr0)).rewrite
    (Z := p.z0) (A := 4) (B := -1/9*p.y)
    (C := -9424/81+16/9*p.kappa) (D := 6640/729*p.y+59450/5373*p.U+5375/21492*p.t-35750/5373*p.W)
    (by rw [Frame.z0,zeta]; ring) (by ring) (by ring) (by ring) (by ring)
  have dqb := dq.bound (-100) 100 (by decide +kernel)
  norm_num at dqb
  have e1 : p.a*p.Q ∈ Set.Icc (0:ℝ) 1 := by rw [← aq hv]; exact ⟨(LogisticModelInference.sigmoid_range _).1.le,(LogisticModelInference.sigmoid_range _).2.le⟩
  have rr1 := remainder hx xp 1 (hiddenResidue sm e1 (show |p.dq| ≤ 100 by rw [abs_le]; exact dqb))
  have z1 := (dq.mul (((rat hx 1 1).add ((rat hx (-1) 1).mul (a.mul Q))).add rr1)).rewrite
    (Z := p.z1) (A := 4) (B := -1/9*p.y)
    (C := 1400/27-20/9*p.kappa) (D := -1364/243*p.y+15250/1791*p.W+1715/7164*p.t-20350/1791*p.U)
    (by rw [Frame.z1,zeta]; ring) (by ring) (by ring) (by ring) (by ring)
  have lastb := last.bound (-100) 100 (by decide +kernel)
  norm_num at lastb
  have e2 : p.a*p.G ∈ Set.Icc (0:ℝ) 1 := by rw [← ag hv]; exact ⟨(LogisticModelInference.sigmoid_range _).1.le,(LogisticModelInference.sigmoid_range _).2.le⟩
  have rr2 := remainder hx xp 1 (hiddenResidue sm e2 (show |(p.db+2*p.dq)| ≤ 100 by rw [abs_le]; exact lastb))
  have z2 := (last.mul (((rat hx 1 1).add ((rat hx (-1) 1).mul (a.mul G))).add rr2)).rewrite
    (Z := p.z2) (A := 12) (B := -1/3*p.y)
    (C := 3368/81-8/3*p.kappa) (D := -62650/5373*p.U+15665/21492*p.t+55750/5373*p.W-3740/729*p.y)
    (by rw [Frame.z2,zeta]; ring) (by ring) (by ring) (by ring) (by ring)

  -- The signed logit changes have the common leading term 1/2. The tᵢ bound
  -- is also used to control the discrete output corrections cRᵢ.
  have t0 := ((((((rat hx 2 1).mul b0).add ((rat hx (-1) 1).mul ((rat hx 2 1).mul b1))).add b2).add
      ((rat hx (-1) 1).mul ell)).add ((rat hx (-1) 1).mul (P.mul (V.add ((rat hx (-1) 1).mul (F.mul
      z0)))))).rewrite
    (Z := p.t0) (A := 0) (B := 1025/597*p.U+103/4776*p.t-2675/597*p.W-2/3*p.y)
    (C := -78968/81+56/3*p.kappa+5/162*p.y*p.y)
    (D := 485200/5373*p.U-5030/5373*p.t-346000/5373*p.W+26284/243*p.y-44/81*p.kappa*p.y)
    (by rw [Frame.t0]; ring) (by ring) (by ring) (by ring) (by ring)
  have t0b := t0.bound (-1000) 1000 (by decide +kernel)
  norm_num at t0b
  have cR0 := remainder hx xp 1 (outputResidue sm hn hv m0b (show |p.t0| ≤ 1000 by rw [abs_le]; exact t0b))
  have dA := (cR0.add (m0.mul (E0.add ((rat hx (-1) 1).mul (((rat hx 2 1).mul ((rat hx 1 1).add
      ((rat hx (-1) 1).mul (a.mul E0)))).mul t0))))).rewrite
    (Z := p.dA) (A := 0) (B := -4100/597*p.U-103/1194*p.t+10700/597*p.W+8/3*p.y)
    (C := 315872/81-224/3*p.kappa-10/81*p.y*p.y)
    (D := -701600/1791*p.U+6020/1791*p.t+604000/1791*p.W-102256/243*p.y+176/81*p.kappa*p.y)
    (by rw [Frame.dA,phiAt,phi,corr]; ring) (by ring) (by ring) (by ring) (by ring)
  have t1 := (((((rat hx (-1) 1).mul b0).add ((rat hx 3 1).mul b1)).add ((rat hx (-1) 1).mul
      ((rat hx 2 1).mul b2))).add ((rat hx (-1) 1).mul (Q.mul (V.add ((rat hx (-1) 1).mul (F.mul
      z1)))))).rewrite
    (Z := p.t1) (A := 0) (B := -25/199*p.U+10/199*p.t+1400/199*p.W-8/27*p.y)
    (C := 34112/243-112/27*p.kappa+4/729*p.y*p.y)
    (D := -355600/16119*p.U+3338/16119*p.t+252400/16119*p.W-34240/2187*p.y+88/729*p.kappa*p.y)
    (by rw [Frame.t1]; ring) (by ring) (by ring) (by ring) (by ring)
  have t1b := t1.bound (-1000) 1000 (by decide +kernel)
  norm_num at t1b
  have cR1 := remainder hx xp 1 (outputResidue sm hn hv m1b (show |p.t1| ≤ 1000 by rw [abs_le]; exact t1b))
  have dB := (cR1.add (m1.mul (E1.add ((rat hx (-1) 1).mul (((rat hx 2 1).mul ((rat hx 1 1).add
      ((rat hx (-1) 1).mul (a.mul E1)))).mul t1))))).rewrite
    (Z := p.dB) (A := 0) (B := 225/199*p.U-90/199*p.t-12600/199*p.W+8/3*p.y)
    (C := -34112/27+112/3*p.kappa-4/81*p.y*p.y)
    (D := 354800/1791*p.U-1006/597*p.t-69200/597*p.W+3776/27*p.y-88/81*p.kappa*p.y)
    (by rw [Frame.dB,phiAt,phi,corr]; ring) (by ring) (by ring) (by ring) (by ring)
  have t2 := (((b0.add ((rat hx (-1) 1).mul ((rat hx 4 1).mul b1))).add ((rat hx 3 1).mul b2)).add (G.mul
      (V.add ((rat hx (-1) 1).mul (F.mul z2))))).rewrite
    (Z := p.t2) (A := 0) (B := -250/597*p.U+1/1194*p.t-5900/597*p.W) (C := 0) (D := 0)
    (by rw [Frame.t2]; ring) (by ring) (by ring) (by ring) (by ring)
  have t2b := t2.bound (-1000) 1000 (by decide +kernel)
  norm_num at t2b
  have cR2 := remainder hx xp 1 (outputResidue sm hn hv m2b (show |p.t2| ≤ 1000 by rw [abs_le]; exact t2b))

  -- The linear and quadratic terms in the weighted sum reduce to
  -- 8y and 111200/81 − 2y²/9. Keep the cubic term to bound the residual.
  have forcing := ((((((rat hx 2 1).mul (((E0.mul m0).add (((rat hx 2 1).mul E1).mul m1)).add (E2.mul
      m2))).add ((rat hx 4 1).mul (ell.add (P.mul (V.add ((rat hx (-1) 1).mul (F.mul z0))))))).add
      (((rat hx 18 1).mul Q).mul (V.add ((rat hx (-1) 1).mul (F.mul z1))))).add ((rat hx (-1) 1).mul
      (((rat hx 11 1).mul G).mul (V.add ((rat hx (-1) 1).mul (F.mul z2)))))).add ((rat hx (-1) 1).mul
      (((rat hx 2 1).mul a).mul (((b0.mul t0).add (((rat hx 2 1).mul b1).mul t1)).add (b2.mul t2))))).rewrite
    (Z := p.forcing) (A := 0) (B := 8*p.y) (C := 111200/81-2/9*p.y*p.y) (D := -34288/243*p.y)
    (by rw [Frame.forcing]; ring) (by ring) (by ring) (by ring) (by ring)
  have force := (forcing.add ((cR0.add ((rat hx 2 1).mul cR1)).add cR2)).rewrite
    (Z := p.forcing+(p.corr p.s.x p.t0+2*p.corr p.s.y p.t1+p.corr p.s.z p.t2)) (A := 0) (B := 8*p.y)
    (C := 111200/81-2/9*p.y*p.y) (D := -34288/243*p.y)
    (by ring) (by ring) (by ring) (by ring) (by ring)
  have dH := (force.add ((rat hx (-1) 1).mul (x.mul t))).rewrite
    (Z := -p.drop) (A := 0) (B := 8*p.y-1*p.t) (C := 111200/81-2/9*p.y*p.y) (D := -34288/243*p.y)
    (by rw [drop_eq hv,← nt]; ring) (by ring) (by ring) (by ring) (by ring)

  -- Compute the rates for the two hidden coordinates and the two mixed row errors.
  have dP := (P.mul (R.add ((rat hx (-1) 1).mul ((F.mul F).mul z0)))).rewrite
    (Z := p.dP) (A := 0) (B := 10/9*p.y)
    (C := 50320/81-160/9*p.kappa-5/162*p.y*p.y)
    (D := -482000/5373*p.U-230/5373*p.t+326000/5373*p.W-64400/729*p.y+44/81*p.kappa*p.y)
    (by rw [Frame.dP]; ring) (by ring) (by ring) (by ring) (by ring)
  have dQ := (Q.mul (R.add ((rat hx (-1) 1).mul ((F.mul F).mul z1)))).rewrite
    (Z := p.dQ) (A := 0) (B := 16/81*p.y)
    (C := -45824/243+320/81*p.kappa-4/729*p.y*p.y)
    (D := 385600/16119*p.U+184/16119*p.t-260800/16119*p.W+41056/2187*p.y-88/729*p.kappa*p.y)
    (by rw [Frame.dQ]; ring) (by ring) (by ring) (by ring) (by ring)
  have dL := ((((rat hx (-1) 1).mul (rat hx 2 1)).mul dP).add ((rat hx (-1) 1).mul ((rat hx 9 1).mul
      dQ))).rewrite
    (Z := p.dL) (A := 0) (B := -4*p.y)
    (C := 36832/81+1/9*p.y*p.y) (D := -192800/5373*p.U-92/5373*p.t+130400/5373*p.W+5632/729*p.y)
    (by rw [Frame.dL]; ring) (by ring) (by ring) (by ring) (by ring)
  have dK := (dP.add ((rat hx (-1) 1).mul (((rat hx 45 1).mul dQ).mul (rat hx 1 8)))).rewrite
    (Z := p.dK) (A := 0) (B := 0)
    (C := 136240/81-40*p.kappa)
    (D := -1205000/5373*p.U-575/5373*p.t+815000/5373*p.W-141380/729*p.y+11/9*p.kappa*p.y)
    (by rw [Frame.dK]; ring) (by ring) (by ring) (by ring) (by ring)
  have u := ((((rat hx 80 1).mul (rat hx 1 9)).add ((rat hx (-1) 1).mul ((((rat hx 7 1).mul
      (rat hx 16 1)).mul (rat hx 1 25)).mul (rat hx 1 9)))).add (x.mul U)).rewrite
    (Z := p.u) (A := 1888/225) (B := 1*p.U) (C := 0) (D := 0)
    (by rw [nu]; unfold u0 mix; ring) (by ring) (by ring) (by ring) (by ring)
  have w := (((((rat hx (-1) 1).mul (rat hx 16 1)).mul (rat hx 1 9)).add ((((rat hx 4 1).mul
      (rat hx 80 1)).mul (rat hx 1 25)).mul (rat hx 1 9))).add (x.mul W)).rewrite
    (Z := p.w) (A := -16/45) (B := 1*p.W) (C := 0) (D := 0)
    (by rw [nw]; unfold w0 mix'; ring) (by ring) (by ring) (by ring) (by ring)
  have du := (((F.mul F).mul ((dA.add (((rat hx 7 1).mul (rat hx 1 25)).mul dB)).add ((rat hx (-1) 1).mul
      (((rat hx 1 1).mul (rat hx 1 5)).mul dH)))).add ((x.mul R).mul u)).rewrite
    (Z := p.du) (A := 0) (B := -3911/597*p.U-77/5970*p.t+116/597*p.W+136/75*p.y+7552/225)
    (C := 6624448/2025-4816/75*p.kappa-188/2025*p.y*p.y+4*p.U)
    (D := -200752/597*p.U+129374/44775*p.t+545872/1791*p.W-2147072/6075*p.y+3784/2025*p.kappa*p.y-921344/2025)
    (by rw [Frame.du,mix]; ring) (by ring) (by ring) (by ring) (by ring)
  have dw := (((F.mul F).mul ((dB.add (((rat hx 4 1).mul (rat hx 1 25)).mul dA)).add ((rat hx (-1) 1).mul
      (((rat hx 59 1).mul (rat hx 1 200)).mul dH)))).add ((x.mul R).mul w)).rewrite
    (Z := p.dw) (A := 0) (B := 19/597*p.U-817/4776*p.t-36088/597*p.W+11/15*p.y-64/45)
    (C := -705004/675+1904/75*p.kappa-29/8100*p.y*p.y+4*p.W)
    (D := 80848/597*p.U-10274/8955*p.t-110960/1791*p.W+3082/27*p.y-1496/2025*p.kappa*p.y+7808/405)
    (by rw [Frame.dw,mix']; ring) (by ring) (by ring) (by ring) (by ring)

  -- Use only as many coefficients as each face needs. The remaining
  -- terms are bounded on the entire normalized region by kernel reduction.
  obtain ⟨errdL,bdL,eqdL⟩ := dL.cube 15000 (by decide +kernel)
  obtain ⟨errdK,bdK,eqdK⟩ := dK.cube 12000 (by decide +kernel)
  obtain ⟨errforce,bforce,eqforce⟩ := force.fourth 1000000 (by decide +kernel)
  obtain ⟨errdu,bdu,eqdu⟩ := du.quad 6800 (by decide +kernel)
  obtain ⟨errdw,bdw,eqdw⟩ := dw.quad 5800 (by decide +kernel)
  norm_num at bdu bdw bdL bdK bforce
  have iU := r.fastU
  have iW := r.fastW
  have ik := r.hidden
  rw [Set.mem_Icc] at iU iW ik
  have small (n e : ℝ) (h : |e| ≤ n) : |p.x*e| ≤ n/250 := by
    rw [abs_mul,abs_of_pos xp]
    linarith only [mul_le_mul sm.small h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/250)]
  have z := vx hv
  have du' := abs_le.mp (small _ _ bdu)
  have dw' := abs_le.mp (small _ _ bdw)
  have k' := abs_le.mp (small _ _ bdK)
  have l' := abs_le.mp (small _ _ bdL)
  rw [zero_add] at eqdu eqdw
  have hu := congrArg (p.s.v*·) eqdu
  have hw := congrArg (p.s.v*·) eqdw
  dsimp only at hu hw
  rw [← mul_assoc,z,one_mul] at hu hw
  have hk : p.s.v^2*p.dK = 136240/81-40*p.kappa+p.x*errdK := by
    rw [eqdK,zero_add,zero_add,← mul_assoc p.x,← mul_assoc,← sq p.x,← mul_pow,z,one_pow,one_mul]

  -- Discharge the inward-pointing and size inequalities in Estimates.
  refine ⟨by constructor <;> linarith only [Vb],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_le,hu]
    constructor <;> linarith only [iU,iW,tr,yr,du']
  · intro h; rw [hu]; linarith only [h,iW,tr,yr,du']
  · intro h; rw [hu]; linarith only [h,iW,tr,yr,du']
  · rw [abs_le,hw]
    constructor <;> linarith only [iU,iW,tr,yr,dw']
  · intro h; rw [hw]; linarith only [h,iU,tr,yr,dw']
  · intro h; rw [hw]; linarith only [h,iU,tr,yr,dw']
  · have yy : p.y*p.y ≤ 36 := by nlinarith only [yr.1,yr.2]
    have b : 280 ≤ 36832/81+1/9*p.y*p.y+p.x*errdL ∧
        36832/81+1/9*p.y*p.y+p.x*errdL ≤ 625 := by
      constructor <;> linarith only [l',yy,sq_nonneg p.y]
    rw [eqdL,ny]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left b.1 (sq_nonneg p.x)]
    · linarith only [mul_le_mul_of_nonneg_left b.2 (sq_nonneg p.x)]
  · rw [hk,abs_le]; constructor <;> linarith only [ik,k']
  · intro h; rw [hk]; linarith only [h,k']
  · intro h; rw [hk]; linarith only [h,k']
  · have b : |-34288/243*p.y+p.x*errforce| ≤ 8000 := by
      rw [abs_le]; constructor <;> linarith only [yr,abs_le.mp (small _ _ bforce)]
    rw [eqforce,ny,abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp b).1 (pow_pos xp 3).le]
    · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp b).2 (pow_pos xp 3).le]

end
end GeneralizedIntervalArithmetic.XorTail.Frame
