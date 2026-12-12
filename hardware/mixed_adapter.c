#include <lean/lean.h>
#include "mixed_core.h"
#include "directed_core.h"
#pragma STDC FENV_ACCESS ON
LEAN_EXPORT lean_obj_res gia_mixed_product(uint32_t a, uint32_t b, lean_obj_arg world) {
    (void)world;
    uint32_t p;
    lean_object *o = lean_box(0);
    if (gia_half_product(a,b,&p)) {
        o = lean_alloc_ctor(1,1,0); lean_ctor_set(o,0,lean_box_uint32(p));
    }
    return lean_io_result_mk_ok(o);
}
LEAN_EXPORT lean_obj_res gia_mixed_add(uint32_t a, uint32_t b, lean_obj_arg world) {
    (void)world;
    uint32_t l,u;
    lean_object *o = lean_box(0);
    if (gia_single_add(a,b,&l,&u)) {
        lean_object *p = lean_alloc_ctor(0,2,0);
        lean_ctor_set(p,0,lean_box_uint32(l)); lean_ctor_set(p,1,lean_box_uint32(u));
        o = lean_alloc_ctor(1,1,0); lean_ctor_set(o,0,p);
    }
    return lean_io_result_mk_ok(o);
}
/* Qualification-only environment probes, not part of the library contract. */
static fenv_t original;
static int expected_mode, expected_flags;
static uint64_t expected_control;
LEAN_EXPORT lean_obj_res gia_mixed_begin(uint32_t mode, lean_obj_arg world) {
    (void)world;
    const int modes[] = {FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    int ok = mode < 4 && fegetenv(&original) == 0;
    if (ok) ok = feclearexcept(FE_ALL_EXCEPT) == 0 && fesetround(modes[mode]) == 0 &&
                 feraiseexcept(FE_INVALID | FE_DIVBYZERO) == 0;
    expected_mode = fegetround(); expected_flags = fetestexcept(FE_ALL_EXCEPT);
    expected_control = gia_fp_control();
    return lean_io_result_mk_ok(lean_box(ok));
}
LEAN_EXPORT lean_obj_res gia_mixed_end(lean_obj_arg world) {
    (void)world;
    int ok = fegetround() == expected_mode && fetestexcept(FE_ALL_EXCEPT) == expected_flags &&
             gia_fp_control() == expected_control;
    if (fesetenv(&original) != 0) abort();
    return lean_io_result_mk_ok(lean_box(ok));
}
