// External interval proof of XorPeak.AfterReplay. See PEAK.md for the
// equations, numerical assumptions and induction. No native Lean oracle.
#include <cfenv>
#include <limits>
#ifdef __FAST_MATH__
#error This checker requires strict binary64 arithmetic.
#endif
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string_view>
using namespace std;
void require(bool b, int l) {
  if (!b) {
    printf("failure %d\n", l);
    exit(1);
  }
}
#define CHECK(b) require((b), __LINE__)
double up(double x) { return nextafter(x, INFINITY); }
double dn(double x) { return nextafter(x, -INFINITY); }
// All bounds widen by one representable number after each operation.
struct I {
  double l, h;
  I(double a = 0) : l(a), h(a) {}
  I(double a, double b) : l(a), h(b) { CHECK(isfinite(l) && isfinite(h) && l <= h); }
  double mag() const { return max(-l, h); }
  double mid() const { return (l + h) * .5; }
};
I operator+(I a, I b) { return {dn(a.l + b.l), up(a.h + b.h)}; }
I operator-(I a) { return {-a.h, -a.l}; }
I operator-(I a, I b) { return a + (-b); }
I operator*(I a, I b) {
  double j = a.l * b.l, k = a.l * b.h, m = a.h * b.l, n = a.h * b.h;
  return {dn(min({j, k, m, n})), up(max({j, k, m, n}))};
}
I inv(I a) {
  CHECK(a.l > 0);
  return {dn(1 / a.h), up(1 / a.l)};
}
I operator/(I a, I b) { return a * inv(b); }
I root(I a) {
  CHECK(a.l > 0);
  return {dn(sqrt(a.l)), up(sqrt(a.h))};
}
I sym(double r) { return {-r, r}; }
constexpr int N = 6;
// First derivatives with respect to six state variables and v.
struct D {
  I f;
  array<I, N + 1> g{};
  D(double v = 0) : f(v) {}
  D(I v) : f(v) {}
  D(I v, int i) : f(v) { g[i] = 1; }
};
D operator+(D a, D b) {
  D z(a.f + b.f);
  for (int i = 0; i <= N; i++)
    z.g[i] = a.g[i] + b.g[i];
  return z;
}
D operator-(D a) {
  D z(-a.f);
  for (int i = 0; i <= N; i++)
    z.g[i] = -a.g[i];
  return z;
}
D operator-(D a, D b) { return a + (-b); }
D operator*(D a, D b) {
  D z(a.f * b.f);
  for (int i = 0; i <= N; i++)
    z.g[i] = a.g[i] * b.f + a.f * b.g[i];
  return z;
}
D operator/(D a, D b) {
  D z(a.f / b.f);
  for (int i = 0; i <= N; i++)
    z.g[i] = (a.g[i] - z.f * b.g[i]) / b.f;
  return z;
}
D root(D a) {
  D z(root(a.f));
  for (int i = 0; i <= N; i++)
    z.g[i] = a.g[i] / (2 * z.f);
  return z;
}
I val(I a) { return a; }
I val(D a) { return a.f; }
// x in [0,X]. a + x b + x^2 c + x^3 d.
I X(0, .00401);
struct J {
  I a, b, c, d;
  J(double x = 0) : a(x) {}
  J(I x) : a(x) {}
  J(I x, I y, I z, I t) : a(x), b(y), c(z), d(t) {}
  I second() const { return c + X * d; }
  I first() const { return b + X * second(); }
};
I val(J p) { return p.a + X * p.first(); }
J operator+(J p, J q) { return {p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d}; }
J operator-(J p) { return {-p.a, -p.b, -p.c, -p.d}; }
J operator-(J p, J q) { return p + (-q); }
J operator*(J p, J q) {
  return {p.a * q.a, p.a * q.b + p.b * q.a, p.a * q.c + p.b * q.b + p.c * q.a,
          p.a * q.d + p.b * q.second() + p.c * q.first() + p.d * val(q)};
}
J operator/(J p, J q) {
  I a = p.a / q.a, b = (p.b - a * q.b) / q.a, c = (p.c - a * q.c - b * q.b) / q.a;
  return {a, b, c, (p.d - a * q.d - b * q.second() - c * q.first()) / val(q)};
}
J root(J p) {
  I a = root(p.a), b = p.b / (2 * a), c = (p.c - b * b) / (2 * a);
  return {a, b, c, (p.d - 2 * b * c - X * c * c) / (root(val(p)) + a + X * (b + X * c))};
}
template <class T> using Vec = array<T, N>;
template <class T> T sq(T x) { return x * x; }
// For e=1/(1+exp(logit)), return K and rem with
// e_next=e*(1-h*d*K), K=(1-e)+h*rem.
template <class T> T change(T u, T d, T h, T &rem) {
  CHECK(val(h * d).mag() < .01);
  T t = I(.49, .51), f = 1 + h * d * t;
  rem = (1 - u) * d * (t - (1 - u) * f) / (1 + h * d * (1 - u) * f);
  return (1 - u) + h * rem;
}
// Returns Du, Dw, DH, v DL, v DK, Dr/r with D=n times forward
// difference. drop is minus v squared times D of the scaled loss.
template <class T> Vec<T> field(T x, Vec<T> y, T &drop, T &V, T &h) {
  auto [u, w, H, L, K, r] = y;
  T a = x * x;
  h = r * r * a * a;
  T Q = (36 - L - 2 * K) * 4 / 81, P = K + 45 * Q / 8;
  T G = a * a * P * Q * Q / ((1 - a * P) * sq(1 - a * Q) + a * a * a * P * Q * Q);
  T A = (u + .2 * H - .28 * (w + .295 * H)) / (1 - T(.28) * .16), B = w + .295 * H - .16 * A,
    C = H - A - 2 * B;
  T m0 = 2 + a * A, m1 = 4.5 + a * B, m2 = 5.5 + a * C;
  T e = r * root(2 * m0), f = r * root(2 * m1), g = r * root(2 * m2);
  T b0 = A - e * m0, b1 = B - f * m1, b2 = C - g * m2;
  T c0 = 2 + a * b0, c1 = 4.5 + a * b1, c2 = 5.5 + a * b2;
  T l = P * c0 + 2 * Q * c1 - G * c2;
  V = 2 + a * (b0 - l);
  T j = P * (1 - a * P) * c0, k = Q * (1 - a * Q) * c1, m = G * (1 - a * G) * c2;
  T p = j - 2 * k + m, q = 3 * k - j - 2 * m;
  T F = 1 + h * x * V, R = 2 * V + h * x * V * V, tmp;
  T z0 = p * change(a * P, x * p, h, tmp), z1 = q * change(a * Q, x * q, h, tmp),
    z2 = (p + 2 * q) * change(a * G, x * (p + 2 * q), h, tmp);
  T t0 = 2 * b0 - 2 * b1 + b2 - l - P * (V - F * z0);
  T t1 = -b0 + 3 * b1 - 2 * b2 - Q * (V - F * z1);
  T t2 = b0 - 4 * b1 + 3 * b2 + G * (V - F * z2);
  auto phi = [&](T mass, T E, T t) {
    T d = .5 + a * t, rem, K1 = change(a * E, d, h, rem);
    return mass * r * r * a * (-2 * d * rem - 2 * d * K1 + (1 + h) * sq(d * K1));
  };
  T da = phi(m0, e, t0), db = phi(m1, f, t1), dc = phi(m2, g, t2);
  // Expand the weighted sum to keep the cancellation of the linear terms.
  T forcing = 2 * (e * m0 + 2 * f * m1 + g * m2) + 4 * (l + P * (V - F * z0)) +
              18 * Q * (V - F * z1) - 11 * G * (V - F * z2) -
              2 * a * (b0 * t0 + 2 * b1 * t1 + b2 * t2);
  drop = H - forcing - (da + 2 * db + dc);
  da = da + m0 * (e - 2 * (1 - a * e) * t0);
  db = db + m1 * (f - 2 * (1 - a * f) * t1);
  T dH = -drop;
  T dP = P * (R - F * F * z0), dQ = Q * (R - F * F * z1);
  T dr = (x * R - 1 / (1 + root(1 + h))) / root(1 + h);
  CHECK(val(V).l > 0);
  return {(F * F * (da + .28 * db - .2 * dH) + x * R * u),
          (F * F * (db + .16 * da - .295 * dH) + x * R * w),
          (F * F * dH + x * R * H),
          (-2 * dP - 9 * dQ),
          (dP - 45 * dQ / 8),
          dr};
}
template <class T> Vec<T> rhs(T v, Vec<T> y, T &drop, T &step) {
  T V, h, x = 1 / v;
  auto z = field(x, y, drop, V, h);
  step = h * V;
  z[3] = x * z[3];
  z[4] = x * z[4];
  z[5] = y[5] * z[5];
  for (auto &c : z)
    c = c / V;
  return z;
}
// The five integer lower endpoints are proved by XorPeak.restart.
// For |z| <= 1 the degree-20 exponential has error at most 3/21!.
I exponential(I t) {
  I z = t / 32;
  CHECK(z.mag() <= 1);
  I e = 1;
  for (int i = 20; i > 0; i--)
    e = 1 + z * e / i;
  e = e + sym(1e-18);
  for (int i = 0; i < 5; i++)
    e = e * e;
  return e;
}
I err(I z) { return inv(1 + exponential(z)); }
Vec<I> restart(I &v) {
  auto box = [](double k) { return I(k, k + 1) / 1e13; };
  I d = -box(-92476427524229.), w = -box(-90864186344896.), b = box(36636982509855.),
    c = box(139648294710782.);
  v = -box(-194871868759386.);
  I P = sq(v) * err(b), Q = sq(v) * err(w - b), g = err(2 * w - b);
  I A = sq(v) * (50000 * sq(err(v - P / v - c)) - 2);
  I B = sq(v) * (50000 * sq(err(c - d - Q / v)) - 4.5);
  I C = sq(v) * (50000 * sq(err(2 * d - c + v * g)) - 5.5);
  I H = A + 2 * B + C;
  return {A + .28 * B - .2 * H, B + .16 * A - .295 * H, H,
          36 - 2 * P - 9 * Q,   P - 45 * Q / 8,         sq(v) / root(I(100000))};
}

I u0 = (80 - I(.28) * 16) / 9, w0 = (-16 + I(.16) * 80) / 9, jConst = I(111200) / 81;

// Check the whole exit box, including a possible one-step overshoot.
void entry(I v, Vec<I> y) {
  auto [u, w, H, L, K, r] = y;
  I x = inv(v), U = (u - u0) * v, W = (w - w0) * v;
  CHECK(v.l >= 250 && x.h <= X.h);
  CHECK(U.l >= -4 && U.h <= 12 && W.mag() <= 1);
  CHECK((L * sq(v)).l >= 1000 && (L * v).h <= 6);
  CHECK(K.l >= 0 && (K * sq(v)).h <= 90);
  CHECK(r.h <= sq(sq(x)).l);
  CHECK((H - 8 * L - jConst * sq(x) - 28 * x * L).l > 0 && (11 * L - H).l > 0);
}

// For Lean proposals use wider slabs, averaging several midpoint slopes.
// The proposals are only hints. Lean checks the discrete inequalities
// directly, including all transfers and the first and last enclosures.
Vec<I> proposalSlope(double v, I dur, Vec<I> y, const Vec<double>& a) {
  int count = static_cast<int>(ceil(dur.h / .025));
  I dx = dur / count, drop, step;
  for (int i = 0; i < count; i++) {
    auto left = rhs(v + i * dx, y, drop, step);
    Vec<I> half;
    for (int j = 0; j < N; j++)
      half[j] = y[j].mid() + dx * .5 * left[j].mid();
    auto mid = rhs(v + (i + .5) * dx, half, drop, step);
    for (int j = 0; j < N; j++)
      y[j] = y[j].mid() + dx * mid[j].mid();
  }
  for (int j = 0; j < N; j++)
    y[j] = (y[j] - a[j]) / dur;
  return y;
}

void bridge(bool propose) {
  double v = 19.487186875938;
  I start;
  auto init = restart(start);
  CHECK(start.l >= v);
  double overlap = propose ? 1e-9 : (start - v).h;
  Vec<double> a, rad, prior{}, growth{};
  for (int i = 0; i < N; i++) {
    a[i] = init[i].mid();
    rad[i] = (init[i] - a[i]).mag() + (propose ? 1e-7 : 0);
  }
  int n = 0;
  for (; v < 251; n++) {
    double end = v + (propose ? min(.044 * pow(v / 20, 1.65), .102) : .01);
    I dur = I(end) - v, span(0, dur.h);
    CHECK(overlap >= 0 && overlap < dur.l);
    I drop, step;
    Vec<I> y;
    for (int i = 0; i < N; i++)
      y[i] = a[i];
    // Midpoint slope proposal. Acceptance only uses the inequalities below.
    Vec<I> mid;
    if (propose) {
      mid = proposalSlope(v, dur, y, a);
    } else {
      mid = rhs(I(v), y, drop, step);
      for (int i = 0; i < N; i++)
        y[i] = a[i] + dur * .5 * mid[i];
      mid = rhs(v + dur * .5, y, drop, step);
    }
    Vec<double> b, r, B, w;
    for (int i = 0; i < N; i++) {
      b[i] = mid[i].mid();
      // Include the preceding slab until its last possible crossing,
      // allowing for a new slope and radius shrinkage up to 9*rad.
      r[i] = (I(rad[i]) +
              I(overlap) * ((I(prior[i]) - b[i] + sym(abs(growth[i]))).mag() + 10 * I(rad[i])))
                 .h;
      if (propose)
        r[i] = r[i] + 1e-13 * abs(a[i]) + 1e-22;
      w[i] = propose ? 1.05 * r[i] + 1e-22 : 1.2 * r[i] + 1e-15;
      B[i] = 0;
    }
    for (int it = 0;; it++) {
      CHECK(it < (propose ? 20 : 15));
      Vec<D> box;
      for (int i = 0; i < N; i++)
        box[i] = D(a[i] + span * b[i] + sym(w[i]), i);
      D z, dv;
      // Mean value bounds along the center line and out to each face.
      auto J = rhs(D(v + span, N), box, z, dv);
      Vec<I> cen;
      for (int i = 0; i < N; i++)
        cen[i] = a[i] + dur * .5 * b[i];
      auto residual = rhs(v + dur * .5, cen, drop, step);
      bool ok = true;
      for (int i = 0; i < N; i++) {
        I vel = J[i].g[N];
        for (int j = 0; j < N; j++)
          vel = vel + J[i].g[j] * b[j];
        I err = residual[i] - b[i] + vel * sym(dur.h * .5);
        // Diagonal contribution is signed. Off-diagonal terms use magnitudes.
        auto needed = [&](I t) {
          // Solve for the diagonal contribution to B directly on wider slabs.
          I radius = propose ? I(r[i]) : r[i] + t * B[i];
          I rhs0 = I(err.mag()) + J[i].g[i] * radius;
          for (int j = 0; j < N; j++)
            if (i != j)
              rhs0 = rhs0 + J[i].g[j].mag() * (r[j] + t * B[j]);
          return propose ? (rhs0 / (1 - t * J[i].g[i].h)).h : rhs0.h;
        };
        CHECK((1 + dv.f * J[i].g[i]).l > 0);
        double req = max({needed(0), needed(dur), ((propose ? -8 : -9) * I(rad[i])).h});
        if (req > B[i] || it == 0) {
          B[i] = req + .05 * abs(req) + (propose ? 1e-14 : 1e-28);
          ok = false;
        }
        if ((r[i] + span * B[i]).h > w[i]) {
          w[i] = 1.1 * (r[i] + span * B[i]).h;
          ok = false;
        }
      }
      if (!ok)
        continue;
      // Bound the drop on every state in the accepted slab.
      D zc, unused;
      Vec<D> point;
      for (int i = 0; i < N; i++)
        point[i] = cen[i];
      rhs(D(v + dur * .5), point, zc, unused);
      I vel = z.g[N];
      for (int i = 0; i < N; i++)
        vel = vel + z.g[i] * b[i];
      I certified = zc.f + vel * sym(dur.h * .5);
      for (int i = 0; i < N; i++)
        certified = certified + z.g[i] * sym(w[i]);
      CHECK(certified.l > 0 && dv.f.h < dur.l);
      overlap = propose ? 1.1 * dv.f.h + 1e-15 : dv.f.h;
      if (propose) {
        printf("%.17g %.17g %.17g", v, end, overlap);
        for (const auto& vec : {a, b, r, B})
          for (double x : vec)
            printf(" %.17g", x);
        putchar('\n');
      }
      for (int i = 0; i < N; i++) {
        I next = a[i] + dur * b[i];
        a[i] = next.mid();
        rad[i] = (r[i] + dur * B[i] + (next - a[i]).mag()).h;
        CHECK((r[i] + I(0, (dur + overlap).h) * B[i]).l > 0);
      }
      prior = b;
      growth = B;
      v = end;
      break;
    }
  }
  Vec<I> exitBox;
  for (int i = 0; i < N; i++)
    exitBox[i] = a[i] + sym(rad[i]) + I(0, overlap) * (prior[i] + sym(abs(growth[i])));
  entry(I(v) + I(0, overlap), exitBox);
  if (!propose)
    printf("Restart, %d slabs and invariant entry passed.\n", n);
}

// Analytic cancellations and the induction using these bounds are in PEAK.md.
void barriers() {
  // First coefficients are affine in U,W,t,y. Check the corners for
  // each end of U,W. Interpolate in between.
  for (int mask = 0; mask < 16; mask++) {
    I U = (mask & 1) ? 12 : -4, W = (mask & 2) ? 1 : -1, t = (mask & 4) ? 66 : 0,
      y = (mask & 8) ? 6 : 0;
    J x(0, 1, 0, 0), d, V, h;
    auto z = field(x, Vec<J>{u0 + x * U, w0 + x * W, x * t, x * y, 0, 0}, d, V, h);
    CHECK(z[0].b.mag() < 80 && z[1].b.mag() < 80);
    CHECK((mask & 1) ? z[0].b.h < -33 : z[0].b.l > 58);
    CHECK((mask & 2) ? z[1].b.h < -57 : z[1].b.l > 47);
  }
  // Outward interval jets on closed cells, covering the entire tail.
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 11; j++)
      for (int a = 0; a < 4; a++)
        for (int b = 0; b < 45; b++) {
          I y(i, i + 1), t(6 * j, 6 * j + 6), U(-4 + 4 * a, 4 * a), W(-1, 1), k(2 * b, 2 * b + 2),
              R(0, 1);
          J x(0, 1, 0, 0), d, V, h;
          auto z = field(x, Vec<J>{u0 + x * U, w0 + x * W, x * t, x * y, x * x * k, sq(x * x) * R},
                         d, V, h);
          CHECK(val(V).l > 1.999 && val(V).h < 2.001 && val(h).mag() < 1e-25);
          CHECK(val(z[5]).h < -.45 && val(z[5]).l > -.6);
          CHECK(z[0].second().mag() < 3600 && z[1].second().mag() < 1500);
          CHECK(d.d.mag() < 8000);
          CHECK(z[3].second().l > 280 && z[3].second().h < 625);
          CHECK(z[4].second().mag() < 2000);
          if (b == 0)
            CHECK(z[4].second().l > 1000);
          if (b == 44)
            CHECK(z[4].second().h < -1000);
        }
  puts("Tail bounds passed on 11880 cells.");
}

int main(int argc, char** argv) {
  static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits == 53);
  CHECK(fegetround() == FE_TONEAREST && nextafter(0., 1.) > 0 && dn(0.) < 0);
  bool propose = argc == 2 && string_view(argv[1]) == "--propose";
  CHECK(argc == 1 || propose);
  bridge(propose);
  if (!propose)
    barriers();
  return 0;
}
