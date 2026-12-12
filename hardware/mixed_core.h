#ifndef GIA_MIXED_CORE_H
#define GIA_MIXED_CORE_H
#include <stdint.h>
/* Raw encodings, no Float transport. Success is finite only. */
int gia_half_product(uint32_t a, uint32_t b, uint32_t *out);
int gia_single_add(uint32_t a, uint32_t b, uint32_t *lo, uint32_t *hi);
#endif
