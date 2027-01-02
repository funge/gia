// Check the stored trajectory with binary64 intervals and MPFR fallbacks.
// See ROUNDING.md for the update convention, assumptions and inequalities.
#include <algorithm>
#include <array>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <mpfr.h>
#include <string_view>
using namespace std;
#ifdef __FAST_MATH__
#error Requires strict arithmetic
#endif
#define CHECK(x)                                                                                   \
  do {                                                                                             \
    if (!(x)) {                                                                                    \
      fprintf(stderr, "check failed at %d\n", __LINE__);                                           \
      abort();                                                                                     \
    }                                                                                              \
  } while (0)
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits == 53);
using N = long long;
template <class T> using Vec = array<T, 5>;
using V = Vec<double>;
#define EACH for (int i = 0; i < 5; i++)

double dn(double x) {
  if (x == 0)
    return -0x1p-1074;
  return bit_cast<double>(bit_cast<uint64_t>(x) + (x < 0 ? 1 : -1));
}
double up(double x) { return -dn(-x); }
struct I {
  double l, h;
  I(double x = 0) : l(x), h(x) {}
  I(double a, double b) : l(a), h(b) { CHECK(l <= h && isfinite(l) && isfinite(h)); }
  double mid() const { return (l + h) * .5; }
};
I hull(double a, double b) { return {min(a, b), max(a, b)}; }
I operator+(I x, I y) { return {dn(x.l + y.l), up(x.h + y.h)}; }
I operator-(I x, I y) { return {dn(x.l - y.h), up(x.h - y.l)}; }
I operator*(I x, I y) {
  if (x.l >= 0 && y.l >= 0)
    return {dn(x.l * y.l), up(x.h * y.h)};
  double a = x.l * y.l, b = x.l * y.h, c = x.h * y.l, d = x.h * y.h;
  return {dn(min(min(a, b), min(c, d))), up(max(max(a, b), max(c, d)))};
}
I operator/(I x, I y) {
  CHECK(y.l > 0);
  return {dn(x.l / (x.l < 0 ? y.l : y.h)), up(x.h / (x.h < 0 ? y.h : y.l))};
}

// exp(k/256) times exp(t), 0 <= t < 1/256. Tabulate both endpoints.
I tableExp[8193];
void initExp() {
  mpfr_t z;
  mpfr_init2(z, 128);
  for (int i = 0; i <= 8192; i++) {
    mpfr_set_d(z, i / 256., MPFR_RNDN);
    mpfr_exp(z, z, MPFR_RNDD);
    tableExp[i].l = mpfr_get_d(z, MPFR_RNDD);
    mpfr_nextabove(z);
    tableExp[i].h = mpfr_get_d(z, MPFR_RNDU);
  }
  mpfr_clear(z);
}
template <bool high> double ex(double x) {
  CHECK(x >= 0 && x <= 32);
  int k = int(x * 256);
  double t = x - k / 256.;
  double a = 1 + t * (1 + t * (.5 + t * (1. / 6 + t * (1. / 24 + t / 120))));
  return high ? up(up(up(a)) * tableExp[k].h) : dn(dn(dn(a)) * tableExp[k].l);
}
I logistic(I x) { return I(1) / (1 + I(ex<false>(x.l), ex<true>(x.h))); }

// A second interval type is used only for ambiguous point decisions.
struct M {
  mpfr_t l, h;
  M(double d = 0) {
    mpfr_init2(l, 160);
    mpfr_init2(h, 160);
    mpfr_set_d(l, d, MPFR_RNDN);
    mpfr_set_d(h, d, MPFR_RNDN);
  }
  M(const M &x) : M() { *this = x; }
  M &operator=(const M &x) {
    mpfr_set(l, x.l, MPFR_RNDD);
    mpfr_set(h, x.h, MPFR_RNDU);
    return *this;
  }
  ~M() {
    mpfr_clear(l);
    mpfr_clear(h);
  }
};
M operator+(const M &a, const M &b) {
  M r;
  mpfr_add(r.l, a.l, b.l, MPFR_RNDD);
  mpfr_add(r.h, a.h, b.h, MPFR_RNDU);
  return r;
}
M operator-(const M &a, const M &b) {
  M r;
  mpfr_sub(r.l, a.l, b.h, MPFR_RNDD);
  mpfr_sub(r.h, a.h, b.l, MPFR_RNDU);
  return r;
}
M operator*(const M &a, const M &b) {
  // All products in the point evaluation have nonnegative factors.
  CHECK(mpfr_sgn(a.l) >= 0 && mpfr_sgn(b.l) >= 0);
  M r;
  mpfr_mul(r.l, a.l, b.l, MPFR_RNDD);
  mpfr_mul(r.h, a.h, b.h, MPFR_RNDU);
  return r;
}
M logistic(const M &x) {
  M r;
  mpfr_exp(r.l, x.l, MPFR_RNDD);
  mpfr_exp(r.h, x.h, MPFR_RNDU);
  r = r + 1;
  M s;
  mpfr_ui_div(s.l, 1, r.h, MPFR_RNDD);
  mpfr_ui_div(s.h, 1, r.l, MPFR_RNDU);
  return s;
}

template <class T> struct Field {
  Vec<T> d;
  T loss;
};
// Magnitudes v,c,d,b,w as in XorOrbit. d contains the signed increments
// in these coordinates, i.e. the gradients with signs and factor 1/2.
template <class T> Field<T> field(const Vec<T> &p) {
  const auto &[v, c, d, b, w] = p;
  T l = logistic(b), a = 1 - l, f = logistic(w - b), g = logistic(2 * w - b);
  T x = logistic((v - c) - v * l), y = logistic((c - d) - v * f), z = logistic((2 * d - c) + v * g);
  T A = .5 * x * x * (1 - x), B = .5 * y * y * (1 - y), C = .5 * z * z * (1 - z);
  T H = v * a * l * A, K = v * f * (1 - f) * B, J = v * g * (1 - g) * C;
  return {{a * A - 2 * f * B + g * C, 2 * B - A - C, C - B, H - 2 * K + J, K - J},
          .5 * (x * x + 2 * y * y + z * z)};
}
// Forward derivatives over a rectangle. One seed follows a straight
// stretch of the orbit. Five independent seeds give the full Jacobian.
template <int K> struct Jet {
  I x;
  array<I, K> g{};
  Jet(double a = 0) : x(a) {}
  Jet(I a) : x(a) {}
  friend Jet operator+(const Jet &a, const Jet &b) {
    Jet z(a.x + b.x);
    for (int j = 0; j < K; j++)
      z.g[j] = a.g[j] + b.g[j];
    return z;
  }
  friend Jet operator-(const Jet &a, const Jet &b) {
    Jet z(a.x - b.x);
    for (int j = 0; j < K; j++)
      z.g[j] = a.g[j] - b.g[j];
    return z;
  }
  friend Jet operator*(const Jet &a, const Jet &b) {
    Jet z(a.x * b.x);
    for (int j = 0; j < K; j++)
      z.g[j] = a.g[j] * b.x + b.g[j] * a.x;
    return z;
  }
  friend Jet logistic(const Jet &a) {
    Jet z(logistic(a.x));
    I b = z.x * (z.x - 1);
    for (int j = 0; j < K; j++)
      z.g[j] = a.g[j] * b;
    return z;
  }
};

using Box = Vec<I>;
Box between(V a, V b) {
  Box p;
  EACH
    p[i] = hull(a[i], b[i]);
  return p;
}
V add(V a, V b, N t) {
  EACH
    a[i] += t * b[i];
  return a;
}
void show(V a) {
  for (double x : a)
    printf(" %.17g", x);
  puts("");
  fflush(stdout);
}
N slow = 0;
V delta(V p, Vec<I> r) {
  V m;
  EACH {
    // Addition is monotone, including in the case of a subtraction tie.
    CHECK(r[i].l > 0x1p-900 || r[i].h < -0x1p-900);
    double a = p[i] + r[i].l, b = p[i] + r[i].h;
    if (a != b) {
      slow++;
      Vec<M> z;
      EACH
        z[i] = p[i];
      auto e = field(z);
      EACH {
        double x = mpfr_get_d(e.d[i].l, MPFR_RNDN), y = mpfr_get_d(e.d[i].h, MPFR_RNDN);
        CHECK(x == y && abs(x) > 0x1p-900);
        CHECK(abs(x) < p[i] / 4);
        m[i] = (p[i] + x) - p[i];
      }
      return m;
    }
    CHECK(a > p[i] / 2 && a < 2 * p[i]);
    m[i] = a - p[i];
  }
  return m;
}
V seed() {
  // Magnitudes of XorFast.seed18 in v,c,d,b,w order.
  return {bit_cast<double>(13849550410008965646ull ^ (1ull << 63)),
          bit_cast<double>(4624051118155038488ull),
          bit_cast<double>(13844767614966267603ull ^ (1ull << 63)),
          bit_cast<double>(4615432333838985784ull),
          bit_cast<double>(13844676853856586589ull ^ (1ull << 63))};
}

// Replay from rounded printed parameters, cross-checking the independently
// certified state at 100,000. Resolve the two sides of the original peak.
void prefix() {
  V p{9.4, 6.3, 4.2, 2.2, 6.4};
  I prev;
  for (N n = 0; n <= 100000; n++) {
    auto e = field(between(p, p));
    I score = I(n) * e.loss;
    if (n == 19558)
      CHECK(score.l > up(17.340253848763) && score.h < dn(17.340253848766));
    if (n > 0)
      CHECK(n <= 19558 ? prev.h < score.l : score.h < prev.l);
    if (n == 100000)
      break;
    prev = score;
    V m = delta(p, e.d);
    EACH
      CHECK(abs(m[i]) < p[i] / 4 && m[i] != 0);
    p = add(p, m, 1);
  }
  CHECK(p == seed());
  puts("Matched the 100,000 checkpoint and confirmed the single turn on the prefix.");
}
// Print the five independent signed words in the Lean fixture order.
void words(V p, bool newline = true) {
  for (double x : {-p[2], -p[4], p[3], -p[0], p[1]})
    printf(" %llu", static_cast<unsigned long long>(bit_cast<uint64_t>(x)));
  if (newline)
    puts("");
}

// The sample windows are half open. Keep the original step verifier
// and shorten proposals at their boundaries to expose the exact words.
constexpr N turnStart = 32654624628LL, turnEnd = 32654644628LL, lateStart = 7999000000000LL;
N firstRise = 0;
N replay(V &p, N stop, bool emit = false) {
  V prev{};
  N n = 100000, blocks = 0, singles = 0;
  bool crossed = false;
  while (n < stop) {
    auto e = field(between(p, p));
    V m = delta(p, e.d);
    N limit = stop;
    if (emit)
      for (N edge : {turnStart, turnEnd, lateStart})
        if (n < edge)
          limit = min(limit, edge);
    N t = 1;
    EACH
      CHECK(e.d[i].l > 0 && m[i] > 0 && m[i] < p[i] / 4);
    // Estimate a run length. Acceptance only uses the tests below.
    if (n >= 30000000) {
      double jump = n * 0.0001;
      EACH {
        double u = up(p[i]) - p[i];
        jump = min(jump, n * ((e.d[i].mid() - m[i]) + u * .5) / m[i]);
        jump = min(jump, (ldexp(1., ilogb(p[i]) + 1) - p[i]) / m[i]);
      }
      t = min(limit - n, max(N(1), N(ceil(jump))));
    }
    for (;;) {
      V q = add(p, m, t);
      bool ok = true;
      if (t > 1) {
        EACH
          if (ilogb(p[i]) != ilogb(q[i]))
            ok = false;
        if (ok) {
          // A constant increment stays exact inside one binade.
          // Enclose its derivative along the entire proposed segment.
          Vec<Jet<1>> x;
          EACH {
            x[i].x = I(p[i], q[i]);
            x[i].g[0] = m[i];
          }
          auto d = field(x).d;
          EACH {
            double u = up(p[i]) - p[i];
            I range = e.d[i] + I(0, t - 1) * d[i].g[0];
            if (range.l <= m[i] - .5 * u || range.h >= m[i] + .5 * u)
              ok = false;
          }
        }
      }
      if (ok) {
        auto z = field(between(p, q));
        CHECK((I(n + t) * z.loss).h < 17.34);
        EACH
          CHECK(z.d[i].l > 0);
        if (!firstRise) {
          // d is minus half the gradient, with signs adjusted for
          // magnitudes. Shared d and w each occur twice.
          I dot = 0;
          EACH
            dot = dot + z.d[i] * m[i] * (i == 2 || i == 4 ? 4 : 2);
          I gain = z.loss - I(n + 1, n + t) * dot;
          if (gain.h >= 0) {
            if (t > 1)
              ok = false;
            else {
              CHECK(gain.l > 0);
              firstRise = n;
              words(prev);
              words(p);
              words(q);
              printf("First rise after the peak from %lld, gain in [%.17g,%.17g]", n, gain.l,
                     gain.h);
              show(p);
            }
          }
        }
      }
      if (ok) {
        if (emit) {
          if (t == 1)
            singles++;
          bool boundary = false;
          if (!crossed)
            EACH
              boundary |= ilogb(p[i]) != ilogb(q[i]);
          crossed |= boundary;
          if (n < 100002 || boundary || (n >= turnStart && n < turnEnd) || n >= lateStart) {
            printf("%s %lld %lld", boundary ? "boundary" : "block", n, t);
            words(p, false);
            words(q);
          }
        }
        if (!firstRise)
          prev = add(p, m, t - 1);
        p = q;
        n += t;
        break;
      }
      CHECK(t > 1);
      t = max(N(1), t / 2);
    }
    blocks++;
  }
  if (emit)
    printf("Single steps %lld, longer blocks %lld\n", singles, blocks - singles);
  printf("Reached %lld after %lld blocks (%lld MPFR)", n, blocks, slow);
  show(p);
  return n;
}

struct Tube {
  V low, high;
};
// One unit below is one parameter ulp. The cap is checked before use.
// In this range 2^-45 ulps covers rounding the half-gradient to binary64.
constexpr double pad = 0x1p-45;
N firstPossible[5]{}, firstCertain[5]{};
bool advance(Tube &p, N n, N t, double tol, bool crossing, bool &possible, bool &passed,
             bool &terminal) {
  V u, w, base, extra, cap;
  auto origin = field(between(p.low, p.low));
  Box start = origin.d;
  I startLoss = origin.loss;
  Vec<Jet<5>> x;
  EACH {
    u[i] = up(p.low[i]) - p.low[i];
    w[i] = (p.high[i] - p.low[i]) / u[i];
    CHECK(w[i] >= 0 && t > 0 && t <= 10000000000LL);
    cap[i] = max(1., ceil(start[i].h / u[i]) + 1);
    CHECK(t * cap[i] + w[i] < 0x1p52 && cap[i] <= 64);
    x[i].x = I(p.low[i], p.high[i] + (t * cap[i]) * u[i]);
    if (ilogb(x[i].x.h) != ilogb(p.low[i]))
      return false;
    x[i].g[i] = u[i];
  }
  auto f = field(x);
  int moving = 0;
  terminal = false;
  EACH {
    I r = f.d[i].x / u[i] + I(-pad, pad);
    if (r.l <= 0 || r.h >= 64)
      return false;
    base[i] = floor(dn(r.l + .5));
    extra[i] = floor(up(r.h + .5)) - base[i];
    if (base[i] < 0 || extra[i] > 1 || base[i] + extra[i] > cap[i])
      return false;

    // Use shorter blocks near the first possible unchanged hidden parameters.
    if (base[i] > 0)
      moving++;
    else if (!firstCertain[i] && i >= 3 && t > 8192 &&
             (!firstPossible[i] || n - firstPossible[i] < 1000000000LL))
      return false;
  }
  if (!moving) {
    if (t > 4096)
      return false;
    terminal = true;
    return true;
  }
  // After subtracting base*t, every remaining coordinate y increases
  // by zero or one at a time. Enclose y(j) in a + b*j. The other
  // coordinates give an affine threshold for this coordinate by the
  // mean value theorem. Every pass is valid even without convergence.
  Box a, b;
  EACH {
    a[i] = I(0, w[i]);
    b[i] = I(0, extra[i]);
  }
  V lo{}, hi = w;
  Vec<Box> J;
  EACH
    if (extra[i]) {
      for (int j = 0; j < 5; j++)
        J[i][j] = f.d[i].g[j] / u[i];
      CHECK(J[i][i].h < 0);
    }
  for (int it = 0; it < 100; it++) {
    bool done = true;
    EACH
      if (extra[i]) {
        I A = start[i] / u[i] + I(-pad, pad) - (base[i] + .5), B = 0;
        for (int j = 0; j < 5; j++) {
          B = B + J[i][j] * base[j];
          if (i != j) {
            A = A + J[i][j] * a[j];
            B = B + J[i][j] * b[j];
          }
        }
        I den = 0 - J[i][i];
        A = A / den;
        B = B / den;
        // y_i(t+1) is y_i(t) or y_i(t)+1. An extra unit is
        // possible only below the switching line. A missed unit
        // is possible only above it. Use the last such update.
        double l = min(1., B.l), h = max(0., B.h);
        lo[i] = max(0., ceil(min(double(t), (A + I(l) * (t - 1)).l)));
        hi[i] = min(w[i] + t, floor(max(w[i], ((A + 1) + I(h) * (t - 1)).h)));
        CHECK(lo[i] <= hi[i]);
        double la = min(0., (A - l).l), ha = max(w[i], (A + 1 - h).h);
        if (l > 0 && l <= b[i].h &&
            (I(la) + l * (t * .5)).l > (I(a[i].l) + I(b[i].l) * (t * .5)).h) {
          a[i].l = la;
          b[i].l = l;
          done = false;
        }
        if (h < 1 && h >= b[i].l &&
            (I(ha) + h * (t * .5)).h < (I(a[i].h) + I(b[i].h) * (t * .5)).l) {
          a[i].h = ha;
          b[i].h = h;
          done = false;
        }
      }
    if (done)
      break;
  }
  V left, right;

  EACH {
    left[i] = p.low[i] + (t * base[i] + lo[i]) * u[i];
    right[i] = p.low[i] + (t * base[i] + hi[i]) * u[i];

    if (hi[i] - lo[i] > tol && hi[i] - lo[i] > w[i] * 1.005 + tol * .1 && t > 1)
      return false;
  }
  // All five partial derivatives of loss are negative. The two
  // opposite corners therefore give the extreme losses on each box.
  possible = crossing && (I(n + t) * startLoss).h >= dn(17.340253848763);
  if (possible && t > 8192)
    return false;
  passed = possible && (I(n + t) * field(between(right, right)).loss).l > up(17.340253848766);
  EACH {
    if (!firstPossible[i] && base[i] == 0)
      firstPossible[i] = n;
    // hi < t rules out t consecutive unit increments even if y(0) = 0.
    if (!firstCertain[i] && base[i] == 0) {
      if (!extra[i])
        firstCertain[i] = n;
      else if (hi[i] < t)
        firstCertain[i] = n + t - 1;
    }
  }
  p = {left, right};
  return true;
}
// Search for a box closed under zero/one-ulp steps. No outward move
// is possible on an upper face. Each actual move consumes finite space.
void terminal(Tube p, N n) {
  V u, dir = {100., 80., 106., 0., 0.};
  EACH
    u[i] = up(p.low[i]) - p.low[i];
  for (N k = 1; k < 1000000000; k *= 2) {
    V top = p.high;
    EACH
      top[i] += dir[i] * k * u[i];
    Box all = between(p.low, top);
    auto f = field(all);
    bool ok = true;
    N budget = 0;
    EACH {
      CHECK(ilogb(p.low[i]) == ilogb(top[i]));
      I r = f.d[i] / u[i];
      CHECK(r.l > pad && r.h < 1.49);
      Box face = all;
      face[i] = top[i];
      if ((field(face).d[i] / u[i]).h >= .5 - pad)
        ok = false;
      if (i < 3)
        budget += N((top[i] - p.low[i]) / u[i]);
      else
        CHECK(r.h < .49);
    }
    if (ok) {
      printf("Box lower");
      show(p.low);
      printf("Box upper");
      show(top);
      I loss(field(between(top, top)).loss.l, field(between(p.low, p.low)).loss.h);
      printf("First fixed state between %lld and %lld, L in [%.17g,%.17g]\n", n, n + budget, loss.l,
             loss.h);
      // On the constant tail the first strict crossing is floor(peak/L)+1.
      I ratio = I(dn(17.340253848763), up(17.340253848766)) / loss;
      CHECK(n + budget < ratio.l && ratio.h < 0x1p53);
      printf("Permanent overtaking in [%lld,%lld]\n", N(ratio.l) + 1, N(ratio.h) + 1);
      return;
    }
  }
  abort();
}

void late(V pt, N n, double tol) {
  Tube p{pt, pt};
  N t = n / 100000, early = 0, last = 0, blocks = 0;
  while (n < 600000000000000LL) {
    bool a = false, b = false, finish = false;
    if (!advance(p, n, t, tol, !last, a, b, finish)) {
      CHECK(t > 1);
      t = max(N(1), t / 2);
      continue;
    }
    if (finish) {
      CHECK(last && early);
      printf("Late blocks %lld\n", blocks);
      EACH
        printf("First unchanged %c from >= %lld, upper (0 if unknown) %lld\n", "vcdbw"[i],
               firstPossible[i] ? firstPossible[i] : n, firstCertain[i]);
      terminal(p, n);
      return;
    }
    if (a && !early)
      early = n;
    if (b && !last) {
      last = n + t;
      printf("First overtaking in [%lld,%lld]\n", early, last);
      fflush(stdout);
    }
    n += t;
    blocks++;
    t = min(n / 100000, t * 2);
  }
  abort();
}

int main(int argc, char **argv) {
  bool emit = argc == 2 && string_view(argv[1]) == "--blocks";
  CHECK(emit || argc == 1 || (argc == 2 && string_view(argv[1]) == "--coarse"));
  CHECK(fegetround() == FE_TONEAREST && dn(0) < 0 && up(0) > 0);
  initExp();
  prefix();
  V p = seed();
  N n = replay(p, 8000000000000LL, emit);
  CHECK(firstRise);
  if (emit)
    return 0;
  late(p, n, argc > 1 ? 10000 : 1000);
}
