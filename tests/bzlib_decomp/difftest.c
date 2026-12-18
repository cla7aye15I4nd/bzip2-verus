/* Differential test comparing Verus verus_bzDecompress{Init,,End} against
   C BZ2_bzDecompress{Init,,End} on tests/corpus/d and edge cases.
   Usage: difftest CORPUS_FILES... */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bzlib.h"

extern int verus_bzDecompressInit(bz_stream *strm, int verbosity, int small);
extern int verus_bzDecompress(bz_stream *strm);
extern int verus_bzDecompressEnd(bz_stream *strm);

static uint32_t rng_x;
static uint32_t rng_next(void) {
    rng_x ^= rng_x << 13;
    rng_x ^= rng_x >> 17;
    rng_x ^= rng_x << 5;
    return rng_x;
}

static size_t chunk_size(int mode, size_t rest) {
    if (mode == 1) return rest > 0 ? 1 : 0;
    if (mode == 2) return rest;
    if (rest == 0) return 0;
    uint32_t k = rng_next() % 8;
    uint32_t y = rng_next();
    size_t n = k < 2 ? 1
             : k == 2 ? 1 + (y % 4)
             : k < 6 ? 1 + (y % 256)
             : k == 6 ? 1 + (y % 4096)
             : rest;
    return n < rest ? n : rest;
}

typedef struct {
    long n_alloc;
    long fail_at;
} AllocCtx;

static void *counting_alloc(void *opaque, int items, int size) {
    AllocCtx *ctx = (AllocCtx *)opaque;
    ctx->n_alloc++;
    if (ctx->fail_at != 0 && ctx->n_alloc == ctx->fail_at) return NULL;
    return calloc((size_t)items, (size_t)size);
}

static void counting_free(void *opaque, void *addr) {
    (void)opaque;
    free(addr);
}

static long total_cases = 0;
static long total_calls = 0;
static long total_mismatches = 0;

static void check_eq(const char *tag, int c_val, int v_val) {
    if (c_val != v_val) {
        fprintf(stderr, "MISMATCH [%s]: C=%d Verus=%d\n", tag, c_val, v_val);
        total_mismatches++;
    }
}

static void run_edge_cases(void) {
    bz_stream sc, sv;
    int rc, rv;

    /* NULL stream */
    total_cases++;
    check_eq("init(NULL)", BZ2_bzDecompressInit(NULL, 0, 0), verus_bzDecompressInit(NULL, 0, 0));
    check_eq("decomp(NULL)", BZ2_bzDecompress(NULL), verus_bzDecompress(NULL));
    check_eq("end(NULL)", BZ2_bzDecompressEnd(NULL), verus_bzDecompressEnd(NULL));

    /* Invalid params */
    int bad_smalls[] = { -1, 2, 100 };
    for (int i = 0; i < 3; i++) {
        memset(&sc, 0, sizeof(sc));
        memset(&sv, 0, sizeof(sv));
        total_cases++;
        check_eq("init(bad_small)",
                 BZ2_bzDecompressInit(&sc, 0, bad_smalls[i]),
                 verus_bzDecompressInit(&sv, 0, bad_smalls[i]));
    }
    int bad_verbs[] = { -1, 5, 99 };
    for (int i = 0; i < 3; i++) {
        memset(&sc, 0, sizeof(sc));
        memset(&sv, 0, sizeof(sv));
        total_cases++;
        check_eq("init(bad_verb)",
                 BZ2_bzDecompressInit(&sc, bad_verbs[i], 0),
                 verus_bzDecompressInit(&sv, bad_verbs[i], 0));
    }

    /* NULL state */
    memset(&sc, 0, sizeof(sc));
    memset(&sv, 0, sizeof(sv));
    total_cases++;
    check_eq("decomp(NULL state)", BZ2_bzDecompress(&sc), verus_bzDecompress(&sv));
    check_eq("end(NULL state)", BZ2_bzDecompressEnd(&sc), verus_bzDecompressEnd(&sv));

    /* Allocator fails on 1st call (DState allocation) */
    AllocCtx ac = { 0, 1 }, av = { 0, 1 };
    memset(&sc, 0, sizeof(sc));
    memset(&sv, 0, sizeof(sv));
    sc.bzalloc = counting_alloc; sc.bzfree = counting_free; sc.opaque = &ac;
    sv.bzalloc = counting_alloc; sv.bzfree = counting_free; sv.opaque = &av;
    total_cases++;
    check_eq("init(OOM)", BZ2_bzDecompressInit(&sc, 0, 0), verus_bzDecompressInit(&sv, 0, 0));

    /* Default allocator (bzalloc == NULL, bzfree == NULL) init + end */
    for (int small = 0; small <= 1; small++) {
        memset(&sc, 0, sizeof(sc));
        memset(&sv, 0, sizeof(sv));
        total_cases++;
        rc = BZ2_bzDecompressInit(&sc, 0, small);
        rv = verus_bzDecompressInit(&sv, 0, small);
        check_eq("init(default_alloc)", rc, rv);
        if (rc == BZ_OK && rv == BZ_OK) {
            check_eq("end(default_alloc)", BZ2_bzDecompressEnd(&sc), verus_bzDecompressEnd(&sv));
        }
    }
}

static void run_stream_case(
    const char *label,
    const uint8_t *buf,
    size_t len,
    int small,
    int in_mode,
    int out_mode,
    uint32_t seed,
    long fail_at,
    int use_default_alloc
) {
    total_cases++;
    bz_stream sc, sv;
    AllocCtx ac = { 0, fail_at }, av = { 0, fail_at };
    memset(&sc, 0, sizeof(sc));
    memset(&sv, 0, sizeof(sv));
    if (!use_default_alloc) {
        sc.bzalloc = counting_alloc; sc.bzfree = counting_free; sc.opaque = &ac;
        sv.bzalloc = counting_alloc; sv.bzfree = counting_free; sv.opaque = &av;
    }

    int rc = BZ2_bzDecompressInit(&sc, 0, small);
    int rv = verus_bzDecompressInit(&sv, 0, small);
    if (rc != rv) {
        fprintf(stderr, "MISMATCH [%s] init: C=%d Verus=%d\n", label, rc, rv);
        total_mismatches++;
        return;
    }
    if (rc != BZ_OK) return;

    const size_t OUT_CAP = 65536;
    uint8_t *out_c = (uint8_t *)malloc(OUT_CAP);
    uint8_t *out_v = (uint8_t *)malloc(OUT_CAP);
    if (!out_c || !out_v) {
        fprintf(stderr, "OOM in harness\n");
        exit(2);
    }

    rng_x = seed ? seed : 1;
    size_t pos = 0;
    long max_steps = 200000;
    long step = 0;
    int last_rc = BZ_OK;

    while (step < max_steps) {
        if (sc.avail_in == 0 && pos < len) {
            size_t n = chunk_size(in_mode, len - pos);
            sc.next_in = (char *)(buf + pos);
            sc.avail_in = (unsigned int)n;
            sv.next_in = (char *)(buf + pos);
            sv.avail_in = (unsigned int)n;
            pos += n;
        }
        size_t o_n;
        if (out_mode == 1) {
            o_n = 1;
        } else if (out_mode == 2) {
            o_n = OUT_CAP;
        } else {
            o_n = chunk_size(0, OUT_CAP);
            if (o_n == 0) o_n = 1;
        }
        sc.next_out = (char *)out_c;
        sc.avail_out = (unsigned int)o_n;
        sv.next_out = (char *)out_v;
        sv.avail_out = (unsigned int)o_n;

        rc = BZ2_bzDecompress(&sc);
        rv = verus_bzDecompress(&sv);
        total_calls++;
        step++;

        size_t prod_c = o_n - sc.avail_out;
        size_t prod_v = o_n - sv.avail_out;

        if (rc != rv ||
            sc.avail_in != sv.avail_in ||
            sc.avail_out != sv.avail_out ||
            sc.total_in_lo32 != sv.total_in_lo32 ||
            sc.total_in_hi32 != sv.total_in_hi32 ||
            sc.total_out_lo32 != sv.total_out_lo32 ||
            sc.total_out_hi32 != sv.total_out_hi32 ||
            prod_c != prod_v ||
            (prod_c > 0 && memcmp(out_c, out_v, prod_c) != 0)) {
            fprintf(stderr,
                "MISMATCH [%s] step=%ld small=%d in_m=%d out_m=%d: "
                "rc=%d/%d ain=%u/%u aout=%u/%u tin=%u:%u/%u:%u tout=%u:%u/%u:%u\n",
                label, step, small, in_mode, out_mode,
                rc, rv,
                sc.avail_in, sv.avail_in,
                sc.avail_out, sv.avail_out,
                sc.total_in_hi32, sc.total_in_lo32, sv.total_in_hi32, sv.total_in_lo32,
                sc.total_out_hi32, sc.total_out_lo32, sv.total_out_hi32, sv.total_out_lo32);
            total_mismatches++;
            break;
        }

        last_rc = rc;
        if (rc != BZ_OK) break;
        /* Stop if truncated stream made no progress with no input left */
        if (pos == len && sc.avail_in == 0 && prod_c == 0) break;
    }

    /* If we hit BZ_STREAM_END, also verify calling bzDecompress again yields BZ_SEQUENCE_ERROR */
    if (last_rc == BZ_STREAM_END) {
        rc = BZ2_bzDecompress(&sc);
        rv = verus_bzDecompress(&sv);
        total_calls++;
        if (rc != rv || rc != BZ_SEQUENCE_ERROR) {
            fprintf(stderr, "MISMATCH [%s] post-end: C=%d Verus=%d\n", label, rc, rv);
            total_mismatches++;
        }
    }

    int ec = BZ2_bzDecompressEnd(&sc);
    int ev = verus_bzDecompressEnd(&sv);
    if (ec != ev || sc.state != NULL || sv.state != NULL) {
        fprintf(stderr, "MISMATCH [%s] end: C=%d Verus=%d\n", label, ec, ev);
        total_mismatches++;
    }

    free(out_c);
    free(out_v);
}

int main(int argc, char **argv) {
    run_edge_cases();

    for (int i = 1; i < argc; i++) {
        FILE *f = fopen(argv[i], "rb");
        if (!f) {
            perror(argv[i]);
            return 2;
        }
        fseek(f, 0, SEEK_END);
        long fsz = ftell(f);
        fseek(f, 0, SEEK_SET);
        uint8_t *raw = (uint8_t *)malloc((size_t)(fsz > 0 ? fsz : 1));
        if (!raw) return 2;
        size_t nread = fsz > 0 ? fread(raw, 1, (size_t)fsz, f) : 0;
        fclose(f);

        /* Strip 5-byte corpus header (matching tests/decompress/difftest.c) */
        const uint8_t *data = nread >= 5 ? raw + 5 : raw;
        size_t len = nread >= 5 ? nread - 5 : 0;
        uint32_t seed = nread >= 5
            ? ((uint32_t)raw[1] | ((uint32_t)raw[2] << 8) | ((uint32_t)raw[3] << 16) | ((uint32_t)raw[4] << 24))
            : 1u;

        for (int small = 0; small <= 1; small++) {
            /* Whole-buffer */
            run_stream_case(argv[i], data, len, small, 2, 2, seed, 0, 0);
            /* Random chunks */
            run_stream_case(argv[i], data, len, small, 0, 0, seed ^ 0x9e3779b9u, 0, 0);
            /* Default allocator on whole buffer */
            if (len <= 4096) {
                run_stream_case(argv[i], data, len, small, 2, 2, seed, 0, 1);
            }
            /* 1-byte in / 1-byte out on smaller files (to keep runtime snappy) */
            if (len <= 1024) {
                run_stream_case(argv[i], data, len, small, 1, 1, seed, 0, 0);
            }
            /* Allocator failure during BZ2_decompress (2nd or 3rd alloc) */
            run_stream_case(argv[i], data, len, small, 2, 2, seed, 2, 0);
            if (small == 1) {
                run_stream_case(argv[i], data, len, small, 2, 2, seed, 3, 0);
            }
            /* Truncated stream */
            if (len > 4) {
                run_stream_case(argv[i], data, len / 2, small, 0, 0, seed ^ 12345u, 0, 0);
            }
            /* Bit-flipped corrupt stream */
            if (len > 10) {
                uint8_t *corrupt = (uint8_t *)malloc(len);
                if (corrupt) {
                    memcpy(corrupt, data, len);
                    corrupt[len - 2] ^= 0x55;
                    run_stream_case(argv[i], corrupt, len, small, 2, 2, seed, 0, 0);
                    free(corrupt);
                }
            }
        }
        free(raw);
    }

    printf("files=%d cases=%ld calls=%ld mismatches=%ld\n",
           argc - 1, total_cases, total_calls, total_mismatches);
    return total_mismatches == 0 ? 0 : 1;
}
