# The single turn of the scaled XOR loss

For the [exact-real Figure 3 run](../../XorOrbit.lean), let Sₙ = nLₙ,
where Lₙ is the sum of the four half-squared errors after n updates at
learning rate 1/2. The claim is

- Sₙ < Sₙ₊₁ for 0 ≤ n < 19,558.
- Sₙ₊₁ < Sₙ for every n ≥ 19,558.

Thus 19,558 is the unique global maximizer. This is a **computer-assisted
proof with an external interval calculation**. Lean verifies the first
100,000 comparisons, the restart enclosure, several algebraic lemmas and
the implication from `AfterReplay` to the global result. The proof of
`AfterReplay` below uses [check_peak.cpp](check_peak.cpp). It has not been
formalized end to end. No checker output is imported as a Lean axiom.
The claim concerns exact training only.

## Reproduction and assumptions

From the repository root run

```sh
lake build XorPeakBarrier
lake env lean tests/XorPeak.lean
clang++ -std=c++20 -O2 -ffp-contract=off experiments/sigmoid_xor/check_peak.cpp -o /tmp/xorpeak
/tmp/xorpeak
```

The run on Apple Silicon checked 23,152 slabs and 11,880 tail cells.
The external calculation assumes ordinary IEEE binary64 with gradual
underflow, correctly rounded basic operations and square root, and
correct nextafter. Use round-to-nearest, no contraction or fast math.
Each interval operation widens the rounded endpoints by one floating
point number. Division requires a positive denominator. Constants in the
linear coordinate transform (.28, .2, .16, .295) mean the exact values of
those double literals throughout. The choice is free as long as the same
invertible map is used in both directions. The restart integers and 10¹³
are exactly representable. Centers and slopes proposed by the program
need no accuracy assumption.

[Lean's finite proof](../../XorPeakFinite.lean) uses the existing exact
trajectory checkpoints. [The new replay](../../XorPeakReplay.lean) checks
strict *integer* separation of the two scaled loss intervals at each pair,
with the direction chosen by the starting index. Ten-step blocks are
proposed by evaluation and checked with `decide +kernel`. Adjacent blocks
share an endpoint. At a restart both enclosures contain the same real
iterate. The result covers 0 ≤ n < 100,000. For n = 100,000,
`XorPeak.restart` bounds the five coordinates to decimal boxes of width
10⁻¹³. The checker initializes from exactly these boxes. It evaluates
exp by dividing the argument by 32, using Taylor degree 20 with error
≤ 3/21! < 10⁻¹⁸ on [−1,1], then squaring five times.

## Exact differences in six coordinates

The rest of the proof concerns n ≥ 100,000. Write Df = n(fₙ₊₁ − fₙ),
h = 1/n and use a prime for the next value. All formulas are for discrete
updates, including the factors of 1+h. In the notation of
`XorOrbit.State` write v for the positive magnitude of the negative
readout, b for the hidden bias and wₕ for the magnitude of the shared
hidden input weight. Let a, f, g denote the three hidden activations.
Use the signed logits in that file, in order 00, 01 (also 10), 11.
Set

```
x = 1/v,  r = v²/√n,  h = r²x⁴
P = v²(1−a),  Q = v²f,  G = v²g
L = 36−2P−9Q,  K = P−45Q/8
mᵢ = n errᵢ²/2,  Cᵢ = (2,9/2,11/2)ᵢ,  Aᵢ = (mᵢ−Cᵢ)/x²
H = A₀+2A₁+A₂,  S = 33/2+x²H
u = A₀+.28 A₁−.2 H,  w = A₁+.16 A₀−.295 H
```

Here L without a subscript is an auxiliary hidden coordinate. The
state carried alongside v is (u,w,H,L,K,r). The odds of g are the odds
of f squared times the odds of 1−a, giving the expression for G in
`field`. Write Eᵢ = r√(2mᵢ), so errᵢ = x²Eᵢ. Then
cᵢ = n massᵢ = Cᵢ + x² bᵢ with bᵢ = Aᵢ − Eᵢ mᵢ.
Substitution in `State.next` gives

```
l = P c₀ + 2Q c₁ − G c₂
V = Dv = 2 + x²(b₀−l),  F = v'/v = 1+hxV,  R = 2V+hxV²
(j,k,m) = (P(1−x²P)c₀, Q(1−x²Q)c₁, G(1−x²G)c₂)
p = v Db = j−2k+m,  q = v D(wₕ−b) = 3k−j−2m
```

For U = 1/(1+exp z) with Dz = d, write
exp(hd) = 1 + hd(1 + hdθ). The checker requires |hd| < 0.01,
so Taylor's theorem puts θ in [0.49,0.51], including at zero.
With T = 1+hdθ, the function `change` returns

```
B = (1−U)T / (1+hd(1−U)T) = (1−U) + h rem
rem = (1−U)d(θ−(1−U)T)/(1+hd(1−U)T)
U' = U(1−hdB)
```

Apply this identity to 1−a, f, g with d = xp, xq, x(p+2q).
Write z₀,z₁,z₂ for the resulting B's multiplied respectively by
p,q,p+2q. Thus v DP = P(R−F²z₀) and v DQ = Q(R−F²z₁).
The signed logit changes are dᵢ = 1/2 + x²tᵢ where

```
t₀ = 2b₀−2b₁+b₂−l−P(V−Fz₀)
t₁ = −b₀+3b₁−2b₂−Q(V−Fz₁)
t₂ = b₀−4b₁+3b₂+G(V−Fz₂).
```

Apply `change` to each error using dᵢ. Expanding
mᵢ' = (1+h)mᵢ(1−hdᵢBᵢ)² gives

```
φᵢ = v² Dmᵢ = mᵢ(Eᵢ − 2(1−x²Eᵢ)tᵢ)
               + mᵢ r²x²(−2dᵢ remᵢ − 2dᵢBᵢ + (1+h)(dᵢBᵢ)²)
drop = −v² DS = −φ₀−2φ₁−φ₂
DAᵢ = F²φᵢ + xR Aᵢ,   DH = −F² drop + xR H
Dr/r = (xR − 1/(1+√(1+h)))/√(1+h).
```

The code collects the linear terms of the weighted sum before bounding
it. In particular −4t₀−18t₁−11t₂ contributes −b₀−2b₁−b₂ plus the
terms involving l,P,Q,G. This cancellation is important as x tends to
zero. A positive drop proves strict decrease since S' = S − hx² drop.

## From the restart to large v

Use v as the independent variable. On each slab starting at v₀ with
width δ, let t = v−v₀. For the six coordinates Y the checker encloses

```
Y = a + tb + e,   |eᵢ| ≤ ρᵢ(t) = rᵢ+tBᵢ,   0 ≤ t ≤ δ.
```

Here a,b,r,B are local vectors. Let G = DY/V (`rhs`) and Δ = hV > 0.
Then Y' = Y + ΔG exactly. For the mean value estimates, freeze the six
θ's at any admissible values, including the ones for the current step.
This defines a smooth extension on the entire box. No derivative of a
remainder parameter is needed. The operations on `D` propagate interval
first derivatives by the chain rule.

The box spans the center line plus radii wᵢ ≥ max ρᵢ.
Let J enclose the Jacobian of G in Y. On the center line, bound
|Gᵢ−bᵢ| by Eᵢ using its midpoint value and δ/2 times an upper bound
for |∂ᵥGᵢ + (Jb)ᵢ|. The checker verifies 1+ΔJᵢᵢ > 0 and

```
Eᵢ + sup(Jᵢᵢ)ρᵢ(t) + Σⱼ≠ᵢ sup|Jᵢⱼ| ρⱼ(t) ≤ Bᵢ.
```

It suffices to check both endpoints because the expression is affine.
The mean value estimate from the line to Y now gives
|eᵢ'| ≤ ρᵢ(t)+ΔBᵢ = ρᵢ(t+Δ). Keeping the diagonal contribution
signed captures contraction. The same two mean value estimates for
`drop` give a strictly positive lower bound everywhere in the slab.

One step can cross a slab boundary. The previous line and its radii
are extended to the crossing, at most the verified upper bound ε on
Δ beyond the right endpoint. The endpoint radius `rad` includes the
rounding error of recentering. On entry to the next slab the new
radius at zero covers

```
radᵢ + ε (|bᵢ_old−bᵢ_new| + |Bᵢ_old| + 10 radᵢ).
```

The new slope Bᵢ is at least −9 radᵢ. Thus the new enclosure contains
the crossing point at its actual t in [0,ε]. Initially use the restart
box with zero old slopes. Steps are smaller than a slab, and radii
stay positive through the possible overshoot. At the last crossing
`entry` checks the entire exit box against the invariant below.
If a trajectory stayed in any slab forever, the same one-step argument
would already give strict decrease forever.

## All larger readouts

For v ≥ 250 put u₀,w₀ equal to u,w at (A₀,A₁,H) = (80/9,−16/9,0).
Let J₀ = 111200/81. The invariant is

```
−4 ≤ U = v(u−u₀) ≤ 12,       −1 ≤ W = v(w−w₀) ≤ 1
1000x² ≤ L ≤ 6x,              0 ≤ k = v²K ≤ 90
0 < r ≤ x⁴,                   8L + J₀x² + 28xL ≤ H ≤ 11L.
```

For the calculation write L = xy, H = xt, K = x²k, r = x⁴ρ.
Use the enclosing rectangle y ∈ [0,6], t ∈ [0,66], ρ ∈ [0,1]
and the stated U,W,k ranges. Split y,t,U,k into 6,11,4,45 closed
subintervals respectively. `J` stores enclosures of the coefficients
a,b,c and remainder d in a + xb + x²c + x³d for all 0 ≤ x ≤ 1/250.
The remainder is obtained by exact multiplication, by subtracting the
quadratic quotient times the divisor before dividing, or by rationalizing
the square root against its quadratic approximation. Thus `second()`
encloses c+xd even at x = 0. There is no extrapolation from a finite grid.

### Coefficients used analytically

At x = 0 one has P = 10, Q = 16/9, p = q = 4, V = 2 and all
tᵢ vanish. Hence Du,Dw have zero constant term. Their linear
coefficients are affine in U,W,t,y because these variables enter at
order one and k,ρ enter later. The linear part of (v DP,v DQ) in
(P−10,Q−16/9) has rows (−20,90) and (32/9,−24). Thus v DL has
linear term −4xy and v DK has zero linear term, as the corresponding
linear combination is −40K.

To order two the forcing subtracted from H in `drop` consists of

```
4(2P+9Q) + 4P(2−2P+9Q) + 18Q(2−27Q/2+2P)
    = 8L − (2/9)L² − (64/9)K²
```

plus J₀x². Indeed G and r start at order four, h at order twelve,
and the x²bᵢtᵢ terms have zero quadratic coefficient. In the remaining
explicit x² terms hold P,Q,Aᵢ at their limiting values. The coefficients
in j,k are j₂ = 10(80/9−20), k₂ = (16/9)(−16/9−8). Substitution gives
J₀ by [forcing_coefficient](../../XorPeakBarrier.lean), which also
contains the quadratic identity. Consequently the checked cubic
remainder |d| < 8000 gives

```
drop = H − 8L − J₀x² + (2/9)L² + x³d
H − 8L − J₀x² − 8xL ≤ drop ≤ H − 8L − J₀x² + 10xL.
```

The inequalities use x²/L ≤ 1/1000 and L/x ≤ 6.

### Preservation in one discrete step

The checker bounds V between 1.998 and 2.002, h below 10⁻²⁴, and
Dr/r between −0.61 and −0.44. Thus v increases, 1 ≤ F² ≤ 1.01,
3.99 ≤ R ≤ 4.01 and r'/x'⁴ = (r/x⁴)(1+h Dr/r)F⁴ ≤ r/x⁴,
since F⁴ ≤ 1+0.04h. Positivity follows from the definition of r.

- **U,W.** Write Du = x b + x²c. Corner checks bound |b| ≤ 80,
  with b > 58 at U = −4 and b < −33 at U = 12. Throughout, |c| < 3600.
  Now DU = F(b+xc)+VxU. Within one unit of either face the sign
  points inward, by linear interpolation (b changes by at most 10
  per unit). For W the respective bounds are 80, 47, −57, 1500.
  Use a quarter-unit strip since the slope is at most 80. Both
  differences have magnitude below 100, so h times either difference
  cannot jump across a strip.
- **L.** The checked formula is v DL = −4L + x²ℓ with
  280 < ℓ < 625. Hence −4xL ≤ DL ≤ −3xL, so L' > 0.
  For y = vL, Dy = (V−4F)L + Fx²ℓ < 0 and y' ≤ 6.
  For λ = v²L, Dλ = x[(R−4F²)λ + F²ℓ]. On [1000,1100]
  this is positive. Above 1100 it exceeds −λ, so λ' ≥ 1000.
- **K.** Write v DK = x²b. The checker gives |b| < 2000,
  b > 1000 for k ≤ 2 and b < −1000 for k ≥ 88.
  Dk = x(F²b+Rk) points inward in these strips and |Dk| < 10.
- **H and strict loss decrease.** The two bounds on `drop`, the L
  bounds and the exact update meet all hypotheses of
  [barrier_step](../../XorPeakBarrier.lean) with f = F².
  That Lean lemma gives S' < S and the same two-sided window for H'.

This proves preservation and strict decrease by induction. Together with
the slab argument it supplies the mathematical premise of
[global_of_afterReplay](../../XorPeakFinite.lean), with no unstated gap
between the finite calculation and the infinite tail.
