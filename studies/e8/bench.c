/* Warm in-cache benchmark. Compile separately so the optimizer cannot
   move calls across iterations. Input is a sequence of 256 (w, x) pairs. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

int32_t sq2_e8y(const uint8_t *, const int8_t *);
int32_t sq4_e8y(const uint8_t *, const int8_t *);

enum { BLOCKS = 256, REPEATS = 8192 };
static uint8_t weights[BLOCKS][144];
static int8_t acts[BLOCKS][256];

static double seconds(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(2);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    int four = argv[1][0] == '4';
    size_t bytes = four ? 144 : 84;
    for (int i = 0; i < BLOCKS; i++)
        if (fread(weights[i], 1, bytes, stdin) != bytes ||
            fread(acts[i], 1, 256, stdin) != 256) return 2;
    int32_t (*dot)(const uint8_t *, const int8_t *) = four ? sq4_e8y : sq2_e8y;
    for (int trial = 0; trial < 6; trial++) {
        int64_t check = 0;
        double start = seconds();
        for (int i = 0; i < REPEATS; i++)
            for (int j = 0; j < BLOCKS; j++) check += dot(weights[j], acts[j]);
        double elapsed = seconds() - start;
        if (trial) printf("%.9f %" PRId64 "\n", elapsed, check);
    }
    return 0;
}
