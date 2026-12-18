/* Differential test: Verus high-level FILE* API (verus/bzlib_file) vs C bzlib.c.
 * Tests:
 *   1. BZ2_bzlibVersion
 *   2. Parameter / sequence / error edge cases
 *   3. Write + Read roundtrip on tests/corpus/c (various chunk sizes, blockSize,
 *      workFactor, small=0/1, concatenated streams with bzReadGetUnused + nUnused)
 *   4. Read + unused bytes + error codes on tests/corpus/d (small=0 and small=1,
 *      multiple chunk sizes and nUnused splits)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bzlib.h"

/* Verus extern "C" wrappers */
extern BZFILE* verus_bzWriteOpen(int* bzerror, FILE* f, int blockSize100k, int verbosity, int workFactor);
extern void    verus_bzWrite(int* bzerror, BZFILE* b, void* buf, int len);
extern void    verus_bzWriteClose64(int* bzerror, BZFILE* b, int abandon,
                                    unsigned int* nbytes_in_lo32, unsigned int* nbytes_in_hi32,
                                    unsigned int* nbytes_out_lo32, unsigned int* nbytes_out_hi32);
extern BZFILE* verus_bzReadOpen(int* bzerror, FILE* f, int verbosity, int small, void* unused, int nUnused);
extern void    verus_bzReadClose(int* bzerror, BZFILE* b);
extern int     verus_bzRead(int* bzerror, BZFILE* b, void* buf, int len);
extern void    verus_bzReadGetUnused(int* bzerror, BZFILE* b, void** unused, int* nUnused);
extern const char* verus_bzlibVersion(void);

static int g_mismatches = 0;
static int g_checks = 0;

static unsigned char* read_entire_file(const char* path, size_t* out_len) {
    FILE* f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "cannot open %s\n", path);
        exit(2);
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char* buf = (unsigned char*)malloc((size_t)(sz > 0 ? sz : 1));
    if (!buf) exit(2);
    size_t n = sz > 0 ? fread(buf, 1, (size_t)sz, f) : 0;
    fclose(f);
    *out_len = n;
    return buf;
}

static unsigned char* slurp_stream(FILE* f, size_t* out_len) {
    fflush(f);
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char* buf = (unsigned char*)malloc((size_t)(sz > 0 ? sz : 1));
    if (!buf) exit(2);
    size_t n = sz > 0 ? fread(buf, 1, (size_t)sz, f) : 0;
    *out_len = n;
    return buf;
}

static void check_version(void) {
    const char* cv = BZ2_bzlibVersion();
    const char* vv = verus_bzlibVersion();
    g_checks++;
    if (strcmp(cv, vv) != 0) {
        fprintf(stderr, "MISMATCH bzlibVersion: C='%s' Verus='%s'\n", cv, vv);
        g_mismatches++;
    }
}

static void check_edge_cases(void) {
    FILE* f = tmpfile();
    if (!f) exit(2);

    int ce = 99, ve = 99;
    BZFILE *cb, *vb;
    unsigned char dummy[16] = {0};
    void *cu = NULL, *vu = NULL;
    int cnu = -1, vnu = -1;

    /* WriteOpen param errors */
    int bad_bs[] = {0, 10, -1};
    for (int i = 0; i < 3; i++) {
        cb = BZ2_bzWriteOpen(&ce, f, bad_bs[i], 0, 0);
        vb = verus_bzWriteOpen(&ve, f, bad_bs[i], 0, 0);
        g_checks++;
        if (cb != NULL || vb != NULL || ce != ve) {
            fprintf(stderr, "MISMATCH WriteOpen bad bs=%d: C(%p,%d) V(%p,%d)\n", bad_bs[i], cb, ce, vb, ve);
            g_mismatches++;
        }
    }
    cb = BZ2_bzWriteOpen(&ce, NULL, 1, 0, 0);
    vb = verus_bzWriteOpen(&ve, NULL, 1, 0, 0);
    g_checks++;
    if (cb != NULL || vb != NULL || ce != ve) {
        fprintf(stderr, "MISMATCH WriteOpen NULL f: C=%d V=%d\n", ce, ve);
        g_mismatches++;
    }
    cb = BZ2_bzWriteOpen(&ce, f, 1, 5, 0);
    vb = verus_bzWriteOpen(&ve, f, 1, 5, 0);
    g_checks++;
    if (cb != NULL || vb != NULL || ce != ve) {
        fprintf(stderr, "MISMATCH WriteOpen bad verbosity: C=%d V=%d\n", ce, ve);
        g_mismatches++;
    }
    cb = BZ2_bzWriteOpen(&ce, f, 1, 0, 251);
    vb = verus_bzWriteOpen(&ve, f, 1, 0, 251);
    g_checks++;
    if (cb != NULL || vb != NULL || ce != ve) {
        fprintf(stderr, "MISMATCH WriteOpen bad workFactor: C=%d V=%d\n", ce, ve);
        g_mismatches++;
    }

    /* ReadOpen param errors */
    cb = BZ2_bzReadOpen(&ce, NULL, 0, 0, NULL, 0);
    vb = verus_bzReadOpen(&ve, NULL, 0, 0, NULL, 0);
    g_checks++;
    if (cb != NULL || vb != NULL || ce != ve) { g_mismatches++; }

    cb = BZ2_bzReadOpen(&ce, f, 0, 2, NULL, 0);
    vb = verus_bzReadOpen(&ve, f, 0, 2, NULL, 0);
    g_checks++;
    if (cb != NULL || vb != NULL || ce != ve) { g_mismatches++; }

    cb = BZ2_bzReadOpen(&ce, f, 0, 0, NULL, 1);
    vb = verus_bzReadOpen(&ve, f, 0, 0, NULL, 1);
    g_checks++;
    if (cb != NULL || vb != NULL || ce != ve) { g_mismatches++; }

    cb = BZ2_bzReadOpen(&ce, f, 0, 0, dummy, 5001);
    vb = verus_bzReadOpen(&ve, f, 0, 0, dummy, 5001);
    g_checks++;
    if (cb != NULL || vb != NULL || ce != ve) { g_mismatches++; }

    /* NULL handle calls */
    BZ2_bzWrite(&ce, NULL, dummy, 1);
    verus_bzWrite(&ve, NULL, dummy, 1);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    BZ2_bzWriteClose64(&ce, NULL, 0, NULL, NULL, NULL, NULL);
    verus_bzWriteClose64(&ve, NULL, 0, NULL, NULL, NULL, NULL);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    int cr = BZ2_bzRead(&ce, NULL, dummy, 1);
    int vr = verus_bzRead(&ve, NULL, dummy, 1);
    g_checks++;
    if (cr != vr || ce != ve) { g_mismatches++; }

    BZ2_bzReadClose(&ce, NULL);
    verus_bzReadClose(&ve, NULL);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    BZ2_bzReadGetUnused(&ce, NULL, &cu, &cnu);
    verus_bzReadGetUnused(&ve, NULL, &vu, &vnu);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    /* Sequence errors: calling Read on Write handle & Write on Read handle */
    FILE* f1 = tmpfile();
    FILE* f2 = tmpfile();
    cb = BZ2_bzWriteOpen(&ce, f1, 1, 0, 0);
    vb = verus_bzWriteOpen(&ve, f2, 1, 0, 0);
    g_checks++;
    if (!cb || !vb || ce != ve) { g_mismatches++; }

    BZ2_bzWrite(&ce, cb, dummy, -1);
    verus_bzWrite(&ve, vb, dummy, -1);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    BZ2_bzWrite(&ce, cb, dummy, 0);
    verus_bzWrite(&ve, vb, dummy, 0);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    cr = BZ2_bzRead(&ce, cb, dummy, 4);
    vr = verus_bzRead(&ve, vb, dummy, 4);
    g_checks++;
    if (cr != vr || ce != ve) { g_mismatches++; }

    BZ2_bzReadClose(&ce, cb);
    verus_bzReadClose(&ve, vb);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    /* Abandon close */
    BZ2_bzWriteClose64(&ce, cb, 1, NULL, NULL, NULL, NULL);
    verus_bzWriteClose64(&ve, vb, 1, NULL, NULL, NULL, NULL);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    /* Read handle sequence errors */
    rewind(f1);
    rewind(f2);
    cb = BZ2_bzReadOpen(&ce, f1, 0, 0, NULL, 0);
    vb = verus_bzReadOpen(&ve, f2, 0, 0, NULL, 0);
    g_checks++;
    if (!cb || !vb || ce != ve) { g_mismatches++; }

    BZ2_bzWrite(&ce, cb, dummy, 4);
    verus_bzWrite(&ve, vb, dummy, 4);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    BZ2_bzWriteClose64(&ce, cb, 0, NULL, NULL, NULL, NULL);
    verus_bzWriteClose64(&ve, vb, 0, NULL, NULL, NULL, NULL);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    BZ2_bzReadGetUnused(&ce, cb, &cu, &cnu);
    verus_bzReadGetUnused(&ve, vb, &vu, &vnu);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    cr = BZ2_bzRead(&ce, cb, dummy, 0);
    vr = verus_bzRead(&ve, vb, dummy, 0);
    g_checks++;
    if (cr != vr || ce != ve) { g_mismatches++; }

    BZ2_bzReadClose(&ce, cb);
    verus_bzReadClose(&ve, vb);
    g_checks++;
    if (ce != ve) { g_mismatches++; }

    fclose(f1);
    fclose(f2);
    fclose(f);
}

/* Write two concatenated streams of `data` using C and Verus, then read both back
 * using bzRead + bzReadGetUnused + bzReadOpen(unused, nUnused) and compare everything. */
static void test_write_read_roundtrip(
    const char* name,
    const unsigned char* data,
    size_t len,
    int blockSize100k,
    int workFactor,
    int wchunk,
    int rchunk,
    int small
) {
    FILE* fc = tmpfile();
    FILE* fv = tmpfile();
    if (!fc || !fv) exit(2);

    /* Write two back-to-back bzip2 streams to exercise unused bytes across stream boundary */
    for (int stream_idx = 0; stream_idx < 2; stream_idx++) {
        int ce = 0, ve = 0;
        BZFILE* cb = BZ2_bzWriteOpen(&ce, fc, blockSize100k, 0, workFactor);
        BZFILE* vb = verus_bzWriteOpen(&ve, fv, blockSize100k, 0, workFactor);
        g_checks++;
        if ((cb == NULL) != (vb == NULL) || ce != ve) {
            fprintf(stderr, "MISMATCH WriteOpen %s: C(%p,%d) V(%p,%d)\n", name, cb, ce, vb, ve);
            g_mismatches++;
            goto cleanup;
        }

        size_t off = 0;
        while (off < len) {
            int n = (int)((len - off) < (size_t)wchunk ? (len - off) : (size_t)wchunk);
            BZ2_bzWrite(&ce, cb, (void*)(data + off), n);
            verus_bzWrite(&ve, vb, (void*)(data + off), n);
            g_checks++;
            if (ce != ve) {
                fprintf(stderr, "MISMATCH Write %s off=%zu: C=%d V=%d\n", name, off, ce, ve);
                g_mismatches++;
                goto cleanup;
            }
            off += (size_t)n;
        }

        unsigned int c_in_lo = 1, c_in_hi = 1, c_out_lo = 1, c_out_hi = 1;
        unsigned int v_in_lo = 1, v_in_hi = 1, v_out_lo = 1, v_out_hi = 1;
        BZ2_bzWriteClose64(&ce, cb, 0, &c_in_lo, &c_in_hi, &c_out_lo, &c_out_hi);
        verus_bzWriteClose64(&ve, vb, 0, &v_in_lo, &v_in_hi, &v_out_lo, &v_out_hi);
        g_checks++;
        if (ce != ve || c_in_lo != v_in_lo || c_in_hi != v_in_hi ||
            c_out_lo != v_out_lo || c_out_hi != v_out_hi) {
            fprintf(stderr, "MISMATCH WriteClose64 %s: err(%d,%d) in(%u,%u) out(%u,%u)\n",
                    name, ce, ve, c_in_lo, v_in_lo, c_out_lo, v_out_lo);
            g_mismatches++;
            goto cleanup;
        }
    }

    /* Compare exact compressed output bytes */
    size_t clen = 0, vlen = 0;
    unsigned char* cbytes = slurp_stream(fc, &clen);
    unsigned char* vbytes = slurp_stream(fv, &vlen);
    g_checks++;
    if (clen != vlen || memcmp(cbytes, vbytes, clen) != 0) {
        fprintf(stderr, "MISMATCH compressed bytes %s: clen=%zu vlen=%zu\n", name, clen, vlen);
        g_mismatches++;
    }
    free(cbytes);
    free(vbytes);

    /* Now read BOTH concatenated streams back, passing unused bytes from stream 0 -> stream 1 */
    rewind(fc);
    rewind(fv);

    unsigned char c_unused_copy[BZ_MAX_UNUSED];
    unsigned char v_unused_copy[BZ_MAX_UNUSED];
    int c_nunused = 0, v_nunused = 0;

    unsigned char* c_rbuf = (unsigned char*)malloc((size_t)rchunk);
    unsigned char* v_rbuf = (unsigned char*)malloc((size_t)rchunk);
    if (!c_rbuf || !v_rbuf) exit(2);

    for (int stream_idx = 0; stream_idx < 2; stream_idx++) {
        int ce = 0, ve = 0;
        BZFILE* cb = BZ2_bzReadOpen(&ce, fc, 0, small, c_nunused ? c_unused_copy : NULL, c_nunused);
        BZFILE* vb = verus_bzReadOpen(&ve, fv, 0, small, v_nunused ? v_unused_copy : NULL, v_nunused);
        g_checks++;
        if ((cb == NULL) != (vb == NULL) || ce != ve) {
            fprintf(stderr, "MISMATCH ReadOpen(rt) %s s=%d: C(%p,%d) V(%p,%d)\n", name, stream_idx, cb, ce, vb, ve);
            g_mismatches++;
            break;
        }

        size_t total = 0;
        while (ce == BZ_OK) {
            int cr = BZ2_bzRead(&ce, cb, c_rbuf, rchunk);
            int vr = verus_bzRead(&ve, vb, v_rbuf, rchunk);
            g_checks++;
            if (cr != vr || ce != ve || (cr > 0 && memcmp(c_rbuf, v_rbuf, (size_t)cr) != 0)) {
                fprintf(stderr, "MISMATCH Read(rt) %s s=%d: C(%d,%d) V(%d,%d)\n", name, stream_idx, cr, ce, vr, ve);
                g_mismatches++;
                break;
            }
            if (cr > 0) {
                if (total + (size_t)cr > len || memcmp(c_rbuf, data + total, (size_t)cr) != 0) {
                    fprintf(stderr, "MISMATCH roundtrip data %s s=%d off=%zu\n", name, stream_idx, total);
                    g_mismatches++;
                    break;
                }
                total += (size_t)cr;
            }
        }
        g_checks++;
        if (ce != BZ_STREAM_END || total != len) {
            fprintf(stderr, "MISMATCH roundtrip end %s s=%d: ce=%d total=%zu len=%zu\n", name, stream_idx, ce, total, len);
            g_mismatches++;
        }

        void *cu = NULL, *vu = NULL;
        c_nunused = -1;
        v_nunused = -1;
        BZ2_bzReadGetUnused(&ce, cb, &cu, &c_nunused);
        verus_bzReadGetUnused(&ve, vb, &vu, &v_nunused);
        g_checks++;
        if (ce != ve || c_nunused != v_nunused ||
            (c_nunused > 0 && memcmp(cu, vu, (size_t)c_nunused) != 0)) {
            fprintf(stderr, "MISMATCH ReadGetUnused(rt) %s s=%d: C(%d,%d) V(%d,%d)\n",
                    name, stream_idx, ce, c_nunused, ve, v_nunused);
            g_mismatches++;
        }
        if (c_nunused > 0 && c_nunused <= BZ_MAX_UNUSED) {
            memcpy(c_unused_copy, cu, (size_t)c_nunused);
            memcpy(v_unused_copy, vu, (size_t)v_nunused);
        }

        BZ2_bzReadClose(&ce, cb);
        verus_bzReadClose(&ve, vb);
        g_checks++;
        if (ce != ve) {
            fprintf(stderr, "MISMATCH ReadClose(rt) %s: C=%d V=%d\n", name, ce, ve);
            g_mismatches++;
        }
    }

    free(c_rbuf);
    free(v_rbuf);
cleanup:
    fclose(fc);
    fclose(fv);
}

/* Decompress a corpus/d file with both C and Verus, optionally pre-feeding `n_pre`
 * bytes as `unused` into bzReadOpen, comparing return values, error codes, output
 * bytes, and unused bytes on BZ_STREAM_END. */
static void test_decompress_file(const char* path, int small, int rchunk, int n_pre) {
    size_t flen = 0;
    unsigned char* fdata = read_entire_file(path, &flen);
    if ((size_t)n_pre > flen) n_pre = (int)flen;
    if (n_pre > BZ_MAX_UNUSED) n_pre = BZ_MAX_UNUSED;

    FILE* fc = tmpfile();
    FILE* fv = tmpfile();
    if (!fc || !fv) exit(2);
    if (flen > (size_t)n_pre) {
        fwrite(fdata + n_pre, 1, flen - (size_t)n_pre, fc);
        fwrite(fdata + n_pre, 1, flen - (size_t)n_pre, fv);
    }
    rewind(fc);
    rewind(fv);

    int ce = 0, ve = 0;
    void* pre_ptr = n_pre > 0 ? (void*)fdata : NULL;
    BZFILE* cb = BZ2_bzReadOpen(&ce, fc, 0, small, pre_ptr, n_pre);
    BZFILE* vb = verus_bzReadOpen(&ve, fv, 0, small, pre_ptr, n_pre);
    g_checks++;
    if ((cb == NULL) != (vb == NULL) || ce != ve) {
        fprintf(stderr, "MISMATCH ReadOpen(d) %s small=%d pre=%d: C(%p,%d) V(%p,%d)\n",
                path, small, n_pre, cb, ce, vb, ve);
        g_mismatches++;
        goto done;
    }

    unsigned char* c_rbuf = (unsigned char*)malloc((size_t)rchunk);
    unsigned char* v_rbuf = (unsigned char*)malloc((size_t)rchunk);
    if (!c_rbuf || !v_rbuf) exit(2);

    while (ce == BZ_OK) {
        int cr = BZ2_bzRead(&ce, cb, c_rbuf, rchunk);
        int vr = verus_bzRead(&ve, vb, v_rbuf, rchunk);
        g_checks++;
        if (cr != vr || ce != ve || (cr > 0 && memcmp(c_rbuf, v_rbuf, (size_t)cr) != 0)) {
            fprintf(stderr, "MISMATCH Read(d) %s small=%d chunk=%d pre=%d: C(%d,%d) V(%d,%d)\n",
                    path, small, rchunk, n_pre, cr, ce, vr, ve);
            g_mismatches++;
            break;
        }
    }

    if (ce == BZ_STREAM_END && ve == BZ_STREAM_END) {
        void *cu = NULL, *vu = NULL;
        int cnu = -1, vnu = -1;
        BZ2_bzReadGetUnused(&ce, cb, &cu, &cnu);
        verus_bzReadGetUnused(&ve, vb, &vu, &vnu);
        g_checks++;
        if (ce != ve || cnu != vnu || (cnu > 0 && memcmp(cu, vu, (size_t)cnu) != 0)) {
            fprintf(stderr, "MISMATCH ReadGetUnused(d) %s small=%d: C(%d,%d) V(%d,%d)\n",
                    path, small, ce, cnu, ve, vnu);
            g_mismatches++;
        }
    }

    BZ2_bzReadClose(&ce, cb);
    verus_bzReadClose(&ve, vb);
    g_checks++;
    if (ce != ve) {
        fprintf(stderr, "MISMATCH ReadClose(d) %s: C=%d V=%d\n", path, ce, ve);
        g_mismatches++;
    }

    free(c_rbuf);
    free(v_rbuf);
done:
    fclose(fc);
    fclose(fv);
    free(fdata);
}

int main(int argc, char** argv) {
    check_version();
    check_edge_cases();

    /* Parse "--c <files...> --d <files...>" */
    int mode = 0;
    int c_files = 0, d_files = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--c") == 0) { mode = 1; continue; }
        if (strcmp(argv[i], "--d") == 0) { mode = 2; continue; }
        if (mode == 1) {
            size_t len = 0;
            unsigned char* data = read_entire_file(argv[i], &len);
            /* Vary blockSize, workFactor, write chunk, read chunk, small */
            test_write_read_roundtrip(argv[i], data, len, 1, 0,  17,   13, 0);
            test_write_read_roundtrip(argv[i], data, len, 1, 30, 4096, 257, 1);
            if (c_files < 10) {
                test_write_read_roundtrip(argv[i], data, len, 9, 50, 1, 1, 0);
            }
            free(data);
            c_files++;
        } else if (mode == 2) {
            test_decompress_file(argv[i], 0, 1024, 0);
            test_decompress_file(argv[i], 1, 1024, 0);
            test_decompress_file(argv[i], 0, 19,   7);
            test_decompress_file(argv[i], 1, 31,   15);
            d_files++;
        }
    }

    printf("bzlib_file difftest: c_files=%d d_files=%d checks=%d mismatches=%d\n",
           c_files, d_files, g_checks, g_mismatches);
    return g_mismatches == 0 ? 0 : 1;
}
