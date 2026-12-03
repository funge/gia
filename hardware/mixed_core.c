#include "mixed_core.h"
#include "directed_core.h"
#include <float.h>
#include <string.h>
#pragma STDC FENV_ACCESS ON
#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "Directed bounds require strict floating-point compilation"
#endif
_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && FLT_MAX_EXP == 128 &&
               sizeof(float) == 4 && FLT_EVAL_METHOD == 0,
               "Requires binary32 float without excess precision");

/* Integer encoding of an exact product. This implementation is tested, not
   verified by the representability theorem. No native half multiply is used. */
int gia_half_product(uint32_t a, uint32_t b, uint32_t *out) {
    if (a > 65535 || b > 65535 || (a & 0x7c00) == 0x7c00 ||
        (b & 0x7c00) == 0x7c00) return 0;
    unsigned ea = (a >> 10) & 31, eb = (b >> 10) & 31;
    unsigned na = (a & 1023) + (ea ? 1024 : 0);
    unsigned nb = (b & 1023) + (eb ? 1024 : 0);
    unsigned n = na * nb, sign = ((a ^ b) & 0x8000) << 16;
    if (!n) { *out = sign; return 1; }
    int k = (ea ? (int)ea - 25 : -24) + (eb ? (int)eb - 25 : -24);
    unsigned s = 0;
    for (unsigned v = n; v > 1; v >>= 1) ++s;
    int e = k + (int)s;
    if (s > 23 || e < -126 || e > 127) return 0;
    *out = sign | ((unsigned)(e + 127) << 23) | ((n << (23-s)) & 0x7fffff);
    return 1;
}
static int finite32(uint32_t w) { return (w & 0x7f800000) != 0x7f800000; }
int gia_single_add(uint32_t a, uint32_t b, uint32_t *lo, uint32_t *hi) {
    if (!finite32(a) || !finite32(b) || !gia_fp_control_supported(gia_fp_control())) return 0;
    fenv_t saved, held;
    if (fegetenv(&saved) != 0) return 0;
    int ok = 0;
    if (feholdexcept(&held) != 0) goto restore;
    float af, bf;
    memcpy(&af, &a, 4); memcpy(&bf, &b, 4);
    volatile float av = af, bv = bf;
    if (fesetround(FE_DOWNWARD) == 0 && fegetround() == FE_DOWNWARD &&
        gia_fp_control_supported(gia_fp_control())) {
        volatile float down = av + bv;
        float d = down; memcpy(lo, &d, 4);
        if (fesetround(FE_UPWARD) == 0 && fegetround() == FE_UPWARD &&
            gia_fp_control_supported(gia_fp_control())) {
            volatile float up = av + bv;
            float u = up; memcpy(hi, &u, 4);
            ok = finite32(*lo) && finite32(*hi);
        }
    }
restore:
    if (fesetenv(&saved) != 0) abort();
    return ok;
}
