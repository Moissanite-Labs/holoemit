#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int32_t load8(const uint8_t *p) { return *p; }
static int32_t load16(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, sizeof v);
    return v;
}
static int32_t load32(const uint8_t *p) {
    int32_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

int32_t sq4_e8y(const uint8_t w[static 144], const int8_t x[static 256]) {
    __m512i z0, z1, z2, z3, z4;
    z0 = _mm512_setzero_si512();
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 16)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(15));
    z2 = _mm512_loadu_si512(x + 0);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load8(w + 12));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(16));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load16(w + 4));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(255));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 48)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(15));
    z2 = _mm512_loadu_si512(x + 64);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load8(w + 13));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(16));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load16(w + 6));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(255));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 80)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(15));
    z2 = _mm512_loadu_si512(x + 128);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load8(w + 14));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(16));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load16(w + 8));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(255));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 112)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(15));
    z2 = _mm512_loadu_si512(x + 192);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load8(w + 15));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(16));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load16(w + 10));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(255));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    return _mm512_reduce_add_epi32(z0);
}

int32_t sq2_e8y(const uint8_t w[static 84], const int8_t x[static 256]) {
    __m512i z0, z1, z2, z3, z4;
    z0 = _mm512_setzero_si512();
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 20)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(3));
    z2 = _mm512_loadu_si512(x + 0);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load32(w + 4));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(6, 6, 7, 7, 14, 14, 15, 15, 22, 22, 23, 23, 30, 30, 31, 31));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(4));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load32(w + 4));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 8, 8, 8, 8, 16, 16, 16, 16, 24, 24, 24, 24));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(63));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 20)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(3));
    z2 = _mm512_loadu_si512(x + 64);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load32(w + 8));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(6, 6, 7, 7, 14, 14, 15, 15, 22, 22, 23, 23, 30, 30, 31, 31));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(4));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load32(w + 8));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 8, 8, 8, 8, 16, 16, 16, 16, 24, 24, 24, 24));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(63));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 52)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(3));
    z2 = _mm512_loadu_si512(x + 128);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load32(w + 12));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(6, 6, 7, 7, 14, 14, 15, 15, 22, 22, 23, 23, 30, 30, 31, 31));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(4));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load32(w + 12));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 8, 8, 8, 8, 16, 16, 16, 16, 24, 24, 24, 24));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(63));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    z1 = _mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + 52)));
    z1 = _mm512_srlv_epi32(z1, _mm512_setr_epi32(4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6));
    z1 = _mm512_and_si512(z1, _mm512_set1_epi8(3));
    z2 = _mm512_loadu_si512(x + 192);
    z3 = _mm512_set1_epi8(1);
    z4 = _mm512_set1_epi16(1);
    z1 = _mm512_maddubs_epi16(z1, z2);
    z1 = _mm512_madd_epi16(z1, z4);
    z3 = _mm512_maddubs_epi16(z3, z2);
    z3 = _mm512_madd_epi16(z3, z4);
    z2 = _mm512_set1_epi32(load32(w + 16));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(6, 6, 7, 7, 14, 14, 15, 15, 22, 22, 23, 23, 30, 30, 31, 31));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(1));
    z2 = _mm512_sub_epi32(z2, _mm512_set1_epi32(4));
    z2 = _mm512_mullo_epi32(z2, z3);
    z1 = _mm512_add_epi32(z1, z1);
    z1 = _mm512_add_epi32(z1, z2);
    z2 = _mm512_set1_epi32(load32(w + 16));
    z2 = _mm512_srlv_epi32(z2, _mm512_setr_epi32(0, 0, 0, 0, 8, 8, 8, 8, 16, 16, 16, 16, 24, 24, 24, 24));
    z2 = _mm512_and_si512(z2, _mm512_set1_epi32(63));
    z2 = _mm512_mullo_epi32(z2, z1);
    z0 = _mm512_add_epi32(z0, z2);
    return _mm512_reduce_add_epi32(z0);
}

#include <stdint.h>

static const int16_t cell_dirs[128][4] = {
    {-16384, 0, 0, 0},
    {16384, 0, 0, 0},
    {0, -16384, 0, 0},
    {0, 16384, 0, 0},
    {0, 0, -16384, 0},
    {0, 0, 16384, 0},
    {0, 0, 0, -16384},
    {0, 0, 0, 16384},
    {-8192, -8192, -8192, -8192},
    {-8192, -8192, -8192, 8192},
    {-8192, -8192, 8192, -8192},
    {-8192, -8192, 8192, 8192},
    {-8192, 8192, -8192, -8192},
    {-8192, 8192, -8192, 8192},
    {-8192, 8192, 8192, -8192},
    {-8192, 8192, 8192, 8192},
    {8192, -8192, -8192, -8192},
    {8192, -8192, -8192, 8192},
    {8192, -8192, 8192, -8192},
    {8192, -8192, 8192, 8192},
    {8192, 8192, -8192, -8192},
    {8192, 8192, -8192, 8192},
    {8192, 8192, 8192, -8192},
    {8192, 8192, 8192, 8192},
    {-13255, -8192, -5063, 0},
    {-13255, -8192, 5063, 0},
    {-13255, 8192, -5063, 0},
    {-13255, 8192, 5063, 0},
    {13255, -8192, -5063, 0},
    {13255, -8192, 5063, 0},
    {13255, 8192, -5063, 0},
    {13255, 8192, 5063, 0},
    {-13255, 0, -8192, -5063},
    {-13255, 0, -8192, 5063},
    {-13255, 0, 8192, -5063},
    {-13255, 0, 8192, 5063},
    {13255, 0, -8192, -5063},
    {13255, 0, -8192, 5063},
    {13255, 0, 8192, -5063},
    {13255, 0, 8192, 5063},
    {-13255, -5063, 0, -8192},
    {-13255, 5063, 0, -8192},
    {-13255, -5063, 0, 8192},
    {-13255, 5063, 0, 8192},
    {13255, -5063, 0, -8192},
    {13255, 5063, 0, -8192},
    {13255, -5063, 0, 8192},
    {13255, 5063, 0, 8192},
    {-8192, -13255, 0, -5063},
    {-8192, -13255, 0, 5063},
    {8192, -13255, 0, -5063},
    {8192, -13255, 0, 5063},
    {-8192, 13255, 0, -5063},
    {-8192, 13255, 0, 5063},
    {8192, 13255, 0, -5063},
    {8192, 13255, 0, 5063},
    {-5063, -13255, -8192, 0},
    {5063, -13255, -8192, 0},
    {-5063, -13255, 8192, 0},
    {5063, -13255, 8192, 0},
    {-5063, 13255, -8192, 0},
    {5063, 13255, -8192, 0},
    {-5063, 13255, 8192, 0},
    {5063, 13255, 8192, 0},
    {0, -13255, -5063, -8192},
    {0, -13255, 5063, -8192},
    {0, -13255, -5063, 8192},
    {0, -13255, 5063, 8192},
    {0, 13255, -5063, -8192},
    {0, 13255, 5063, -8192},
    {0, 13255, -5063, 8192},
    {0, 13255, 5063, 8192},
    {-8192, -5063, -13255, 0},
    {-8192, 5063, -13255, 0},
    {8192, -5063, -13255, 0},
    {8192, 5063, -13255, 0},
    {-8192, -5063, 13255, 0},
    {-8192, 5063, 13255, 0},
    {8192, -5063, 13255, 0},
    {8192, 5063, 13255, 0},
    {0, -8192, -13255, -5063},
    {0, -8192, -13255, 5063},
    {0, 8192, -13255, -5063},
    {0, 8192, -13255, 5063},
    {0, -8192, 13255, -5063},
    {0, -8192, 13255, 5063},
    {0, 8192, 13255, -5063},
    {0, 8192, 13255, 5063},
    {-5063, 0, -13255, -8192},
    {5063, 0, -13255, -8192},
    {-5063, 0, -13255, 8192},
    {5063, 0, -13255, 8192},
    {-5063, 0, 13255, -8192},
    {5063, 0, 13255, -8192},
    {-5063, 0, 13255, 8192},
    {5063, 0, 13255, 8192},
    {-8192, 0, -5063, -13255},
    {-8192, 0, 5063, -13255},
    {8192, 0, -5063, -13255},
    {8192, 0, 5063, -13255},
    {-8192, 0, -5063, 13255},
    {-8192, 0, 5063, 13255},
    {8192, 0, -5063, 13255},
    {8192, 0, 5063, 13255},
    {-5063, -8192, 0, -13255},
    {5063, -8192, 0, -13255},
    {-5063, 8192, 0, -13255},
    {5063, 8192, 0, -13255},
    {-5063, -8192, 0, 13255},
    {5063, -8192, 0, 13255},
    {-5063, 8192, 0, 13255},
    {5063, 8192, 0, 13255},
    {0, -5063, -8192, -13255},
    {0, 5063, -8192, -13255},
    {0, -5063, 8192, -13255},
    {0, 5063, 8192, -13255},
    {0, -5063, -8192, 13255},
    {0, 5063, -8192, 13255},
    {0, -5063, 8192, 13255},
    {0, 5063, 8192, 13255},
    {15165, 3580, 3580, 3580},
    {-15165, -3580, -3580, -3580},
    {15165, 3580, -3580, -3580},
    {-15165, -3580, 3580, 3580},
    {15165, -3580, 3580, -3580},
    {-15165, 3580, -3580, 3580},
    {15165, -3580, -3580, 3580},
    {-15165, 3580, 3580, -3580}
};
_Static_assert(sizeof cell_dirs == 1024, "direction table size");

void cell_decode(uint8_t code, int32_t out[4]) {
    const int32_t g = (code >> 7) ? 24300 : 13561;
    for (int j = 0; j < 4; ++j) out[j] = cell_dirs[code & 127][j] * g;
}

#ifndef E8_LIBRARY
/* Records start with a single tag byte. Reject truncated and odd-parity
   records. The two computational entry points assume validated input. */
int main(void) {
    uint8_t w[144];
    int8_t x[256];
    int tag;
    while ((tag = getchar()) != EOF) {
        int32_t y[4];
        size_t count = 1;
        if (tag == 0) {
            int code = getchar();
            if (code == EOF) return 2;
            cell_decode((uint8_t)code, y);
            count = 4;
        } else {
            if (tag != 2 && tag != 4) return 2;
            size_t bytes = tag == 4 ? 144 : 84;
            if (fread(w, 1, bytes, stdin) != bytes ||
                fread(x, 1, sizeof x, stdin) != sizeof x) return 2;
            for (size_t k = tag == 4 ? 16 : 20; k < bytes; k += 8) {
                unsigned parity = 0;
                for (size_t j = 0; j < 8; ++j) parity ^= w[k+j];
                if (parity & (tag == 4 ? 0x11u : 0x55u)) return 3;
            }
            y[0] = tag == 4 ? sq4_e8y(w, x) : sq2_e8y(w, x);
        }
        if (fwrite(y, sizeof *y, count, stdout) != count) return 4;
    }
    return ferror(stdin) || fflush(stdout) != 0;
}
#endif
