/* Differential test of BZ2_bzCompressInit / BZ2_bzCompress / BZ2_bzCompressEnd
 * against Verus translations verus_bzCompressInit / verus_bzCompress / verus_bzCompressEnd.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bzlib.h"

extern int verus_bzCompressInit(bz_stream *strm, int blockSize100k, int verbosity, int workFactor);
extern int verus_bzCompress(bz_stream *strm, int action);
extern int verus_bzCompressEnd(bz_stream *strm);

static unsigned long long g_checks = 0;
static unsigned long long g_mismatches = 0;

static void check_eq(const char *ctx, int a, int b) {
    g_checks++;
    if (a != b) {
        fprintf(stderr, "MISMATCH [%s]: c=%d verus=%d\n", ctx, a, b);
        g_mismatches++;
    }
}

static void check_u32_eq(const char *ctx, unsigned int a, unsigned int b) {
    g_checks++;
    if (a != b) {
        fprintf(stderr, "MISMATCH [%s]: c=%u verus=%u\n", ctx, a, b);
        g_mismatches++;
    }
}

/* Compress `data[0..len)` in lockstep with both C and Verus, using chunked
 * input/output buffers and optional mid-stream BZ_FLUSH at `flush_every` bytes.
 */
static void diff_compress_stream(
    const char *label,
    const unsigned char *data,
    size_t len,
    int blockSize100k,
    int workFactor,
    size_t in_chunk,
    size_t out_chunk,
    size_t flush_every
) {
    bz_stream sc, sv;
    int rc, rv;
    size_t cap = len * 2 + 4096;
    unsigned char *outc = (unsigned char *)malloc(cap);
    unsigned char *outv = (unsigned char *)malloc(cap);
    size_t pos_in = 0;
    size_t pos_out_c = 0, pos_out_v = 0;
    size_t since_flush = 0;
    int step = 0;

    if (!outc || !outv) {
        fprintf(stderr, "OOM\n");
        exit(2);
    }

    memset(&sc, 0, sizeof(sc));
    memset(&sv, 0, sizeof(sv));

    rc = BZ2_bzCompressInit(&sc, blockSize100k, 0, workFactor);
    rv = verus_bzCompressInit(&sv, blockSize100k, 0, workFactor);
    check_eq(label, rc, rv);
    if (rc != BZ_OK || rv != BZ_OK) {
        free(outc);
        free(outv);
        return;
    }

    /* Phase 1: BZ_RUN (with optional BZ_FLUSH) */
    while (pos_in < len) {
        size_t take = len - pos_in;
        if (in_chunk > 0 && take > in_chunk) take = in_chunk;
        int do_flush = 0;
        if (flush_every > 0 && since_flush + take >= flush_every) {
            take = flush_every - since_flush;
            do_flush = 1;
        }

        sc.next_in = (char *)(data + pos_in);
        sc.avail_in = (unsigned int)take;
        sv.next_in = (char *)(data + pos_in);
        sv.avail_in = (unsigned int)take;

        while (sc.avail_in > 0 || sv.avail_in > 0) {
            size_t give_c = cap - pos_out_c;
            size_t give_v = cap - pos_out_v;
            if (out_chunk > 0 && give_c > out_chunk) give_c = out_chunk;
            if (out_chunk > 0 && give_v > out_chunk) give_v = out_chunk;

            sc.next_out = (char *)(outc + pos_out_c);
            sc.avail_out = (unsigned int)give_c;
            sv.next_out = (char *)(outv + pos_out_v);
            sv.avail_out = (unsigned int)give_v;

            rc = BZ2_bzCompress(&sc, BZ_RUN);
            rv = verus_bzCompress(&sv, BZ_RUN);
            step++;

            pos_out_c += give_c - sc.avail_out;
            pos_out_v += give_v - sv.avail_out;

            check_eq(label, rc, rv);
            check_u32_eq(label, sc.avail_in, sv.avail_in);
            check_u32_eq(label, sc.avail_out, sv.avail_out);
            check_u32_eq(label, sc.total_in_lo32, sv.total_in_lo32);
            check_u32_eq(label, sc.total_in_hi32, sv.total_in_hi32);
            check_u32_eq(label, sc.total_out_lo32, sv.total_out_lo32);
            check_u32_eq(label, sc.total_out_hi32, sv.total_out_hi32);
            if (rc != BZ_RUN_OK || rv != BZ_RUN_OK) break;
        }

        pos_in += take;
        since_flush += take;

        if (do_flush) {
            since_flush = 0;
            sc.avail_in = 0;
            sv.avail_in = 0;
            do {
                size_t give_c = cap - pos_out_c;
                size_t give_v = cap - pos_out_v;
                if (out_chunk > 0 && give_c > out_chunk) give_c = out_chunk;
                if (out_chunk > 0 && give_v > out_chunk) give_v = out_chunk;

                sc.next_out = (char *)(outc + pos_out_c);
                sc.avail_out = (unsigned int)give_c;
                sv.next_out = (char *)(outv + pos_out_v);
                sv.avail_out = (unsigned int)give_v;

                rc = BZ2_bzCompress(&sc, BZ_FLUSH);
                rv = verus_bzCompress(&sv, BZ_FLUSH);
                step++;

                pos_out_c += give_c - sc.avail_out;
                pos_out_v += give_v - sv.avail_out;

                check_eq(label, rc, rv);
                check_u32_eq(label, sc.avail_in, sv.avail_in);
                check_u32_eq(label, sc.avail_out, sv.avail_out);
                check_u32_eq(label, sc.total_in_lo32, sv.total_in_lo32);
                check_u32_eq(label, sc.total_in_hi32, sv.total_in_hi32);
                check_u32_eq(label, sc.total_out_lo32, sv.total_out_lo32);
                check_u32_eq(label, sc.total_out_hi32, sv.total_out_hi32);
            } while (rc == BZ_FLUSH_OK && rv == BZ_FLUSH_OK);
        }
    }

    /* Phase 2: BZ_FINISH */
    sc.avail_in = 0;
    sv.avail_in = 0;
    do {
        size_t give_c = cap - pos_out_c;
        size_t give_v = cap - pos_out_v;
        if (out_chunk > 0 && give_c > out_chunk) give_c = out_chunk;
        if (out_chunk > 0 && give_v > out_chunk) give_v = out_chunk;

        sc.next_out = (char *)(outc + pos_out_c);
        sc.avail_out = (unsigned int)give_c;
        sv.next_out = (char *)(outv + pos_out_v);
        sv.avail_out = (unsigned int)give_v;

        rc = BZ2_bzCompress(&sc, BZ_FINISH);
        rv = verus_bzCompress(&sv, BZ_FINISH);
        step++;

        pos_out_c += give_c - sc.avail_out;
        pos_out_v += give_v - sv.avail_out;

        check_eq(label, rc, rv);
        check_u32_eq(label, sc.avail_in, sv.avail_in);
        check_u32_eq(label, sc.avail_out, sv.avail_out);
        check_u32_eq(label, sc.total_in_lo32, sv.total_in_lo32);
        check_u32_eq(label, sc.total_in_hi32, sv.total_in_hi32);
        check_u32_eq(label, sc.total_out_lo32, sv.total_out_lo32);
        check_u32_eq(label, sc.total_out_hi32, sv.total_out_hi32);
    } while (rc == BZ_FINISH_OK && rv == BZ_FINISH_OK);

    check_eq("stream_end_c", rc, BZ_STREAM_END);
    check_eq("stream_end_v", rv, BZ_STREAM_END);

    /* Compare compressed output bytes */
    g_checks++;
    if (pos_out_c != pos_out_v || memcmp(outc, outv, pos_out_c) != 0) {
        fprintf(stderr, "MISMATCH [%s]: output bytes differ (len_c=%zu len_v=%zu)\n",
                label, pos_out_c, pos_out_v);
        g_mismatches++;
    }

    /* Calling compress after BZ_STREAM_END must return BZ_SEQUENCE_ERROR */
    rc = BZ2_bzCompress(&sc, BZ_RUN);
    rv = verus_bzCompress(&sv, BZ_RUN);
    check_eq("post_end_run", rc, rv);
    check_eq("post_end_seq_err", rc, BZ_SEQUENCE_ERROR);

    rc = BZ2_bzCompressEnd(&sc);
    rv = verus_bzCompressEnd(&sv);
    check_eq("end", rc, rv);
    check_eq("end_ok", rc, BZ_OK);

    /* Calling end a second time must return BZ_PARAM_ERROR */
    rc = BZ2_bzCompressEnd(&sc);
    rv = verus_bzCompressEnd(&sv);
    check_eq("double_end", rc, rv);
    check_eq("double_end_err", rc, BZ_PARAM_ERROR);

    free(outc);
    free(outv);
}

static void diff_error_cases(void) {
    bz_stream sc, sv;
    char inbuf[16] = "hello world!!!!";
    char outc[64], outv[64];
    int rc, rv;

    /* NULL stream */
    check_eq("init_null", BZ2_bzCompressInit(NULL, 1, 0, 0), verus_bzCompressInit(NULL, 1, 0, 0));
    check_eq("comp_null", BZ2_bzCompress(NULL, BZ_RUN), verus_bzCompress(NULL, BZ_RUN));
    check_eq("end_null", BZ2_bzCompressEnd(NULL), verus_bzCompressEnd(NULL));

    /* Invalid params */
    memset(&sc, 0, sizeof(sc));
    memset(&sv, 0, sizeof(sv));
    check_eq("bs_0", BZ2_bzCompressInit(&sc, 0, 0, 0), verus_bzCompressInit(&sv, 0, 0, 0));
    check_eq("bs_10", BZ2_bzCompressInit(&sc, 10, 0, 0), verus_bzCompressInit(&sv, 10, 0, 0));
    check_eq("wf_neg", BZ2_bzCompressInit(&sc, 1, 0, -1), verus_bzCompressInit(&sv, 1, 0, -1));
    check_eq("wf_251", BZ2_bzCompressInit(&sc, 1, 0, 251), verus_bzCompressInit(&sv, 1, 0, 251));

    /* state == NULL */
    check_eq("comp_state_null", BZ2_bzCompress(&sc, BZ_RUN), verus_bzCompress(&sv, BZ_RUN));
    check_eq("end_state_null", BZ2_bzCompressEnd(&sc), verus_bzCompressEnd(&sv));

    /* Valid init, then bad action, no-progress BZ_RUN, flush sequence error */
    rc = BZ2_bzCompressInit(&sc, 1, 0, 0);
    rv = verus_bzCompressInit(&sv, 1, 0, 0);
    check_eq("err_init", rc, rv);

    sc.next_in = inbuf; sc.avail_in = 0;
    sc.next_out = outc; sc.avail_out = sizeof(outc);
    sv.next_in = inbuf; sv.avail_in = 0;
    sv.next_out = outv; sv.avail_out = sizeof(outv);

    check_eq("run_no_in", BZ2_bzCompress(&sc, BZ_RUN), verus_bzCompress(&sv, BZ_RUN));
    check_eq("bad_action", BZ2_bzCompress(&sc, 99), verus_bzCompress(&sv, 99));

    /* Start BZ_FLUSH with tiny output buffer (1 byte) so it stays in BZ_M_FLUSHING */
    sc.next_in = inbuf; sc.avail_in = 8;
    sc.next_out = outc; sc.avail_out = 1;
    sv.next_in = inbuf; sv.avail_in = 8;
    sv.next_out = outv; sv.avail_out = 1;
    check_eq("flush_partial", BZ2_bzCompress(&sc, BZ_FLUSH), verus_bzCompress(&sv, BZ_FLUSH));

    /* Wrong action during BZ_M_FLUSHING */
    check_eq("flush_wrong_act", BZ2_bzCompress(&sc, BZ_RUN), verus_bzCompress(&sv, BZ_RUN));
    check_eq("flush_wrong_fin", BZ2_bzCompress(&sc, BZ_FINISH), verus_bzCompress(&sv, BZ_FINISH));

    /* End mid-stream */
    check_eq("end_mid", BZ2_bzCompressEnd(&sc), verus_bzCompressEnd(&sv));
}

static unsigned char *read_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    unsigned char *buf;
    long sz;
    if (!f) {
        fprintf(stderr, "cannot open %s\n", path);
        exit(2);
    }
    fseek(f, 0, SEEK_END);
    sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    buf = (unsigned char *)malloc((size_t)sz + 1);
    if (!buf) exit(2);
    if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(2);
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    int i;
    unsigned char empty[1] = {0};
    unsigned char *big;
    size_t big_len = 210000;
    size_t k;

    /* 1. Error and edge cases */
    diff_error_cases();

    /* 2. Empty input across block sizes and chunking */
    diff_compress_stream("empty_bs1", empty, 0, 1, 0, 1, 1, 0);
    diff_compress_stream("empty_bs9", empty, 0, 9, 250, 0, 0, 0);

    /* 3. Synthetic multi-block input (tests nblock >= nblockMAX, RLE lengths 1..300,
     *    firstBlock transition, blockNo++, workFactor=100 and 250).
     */
    big = (unsigned char *)malloc(big_len);
    if (!big) return 2;
    k = 0;
    /* Various RLE runs: 1, 2, 3, 4, 5, 254, 255, 256, 300 */
    {
        int runs[] = {1, 2, 3, 4, 5, 10, 254, 255, 256, 300};
        size_t r;
        for (r = 0; r < sizeof(runs)/sizeof(runs[0]); r++) {
            int j;
            for (j = 0; j < runs[r] && k < big_len; j++) {
                big[k++] = (unsigned char)(r * 23 + 7);
            }
        }
    }
    /* Fill rest with deterministic pseudo-random bytes */
    {
        unsigned int x = 0x12345678u;
        while (k < big_len) {
            x = x * 1664525u + 1013904223u;
            big[k++] = (unsigned char)(x >> 24);
        }
    }
    diff_compress_stream("big_bs1_full", big, big_len, 1, 0, 0, 0, 0);
    diff_compress_stream("big_bs1_chunked", big, big_len, 1, 250, 4093, 1021, 50000);
    diff_compress_stream("big_bs2_chunked", big, big_len, 2, 100, 7919, 509, 0);
    free(big);

    /* 4. Corpus files */
    for (i = 1; i < argc; i++) {
        size_t len = 0;
        unsigned char *buf = read_file(argv[i], &len);
        diff_compress_stream(argv[i], buf, len, 1, 0, 0, 0, 0);
        diff_compress_stream(argv[i], buf, len, 1, 30, 7, 5, 0);
        diff_compress_stream(argv[i], buf, len, 1, 250, 13, 1, 31);
        diff_compress_stream(argv[i], buf, len, 9, 100, 1, 17, 0);
        free(buf);
    }

    printf("checks=%llu mismatches=%llu\n", g_checks, g_mismatches);
    return g_mismatches == 0 ? 0 : 1;
}
