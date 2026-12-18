/*
 * Differential test harness for verus/cli_io against C bzip2 (build/src/bzip2.c).
 *
 * Tests:
 *  1. verus_compressStream vs C bzip2 on sample1/2/3.ref + tests/corpus/c/*
 *  2. verus_testStream & verus_uncompressStream vs C bzip2 on sample1/2/3.bz2 + tests/corpus/d/*
 *  3. patches/cli-0001: non-bzip2 input with forceOverwrite=1 (-df) -> byte-exact copy, 0 leaks
 *  4. patches/cli-0002: notAStandardFile, countHardLinks, fopen_output_safely,
 *     and F2F compress/uncompress/testf on missing file, directory, symlink, hardlink, regular file
 *  5. patches/cli-0003: corrupt/truncated/bad-magic inputs to verus_testStream -> 0 fd leaks
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <dirent.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <fcntl.h>
#include <errno.h>

/* Verus extern "C" entry points from verus/cli_io/lib.rs */
extern void  verus_compressStream(FILE *stream, FILE *zStream, int blockSize100k, int verbosity, int workFactor);
extern int   verus_uncompressStream(FILE *zStream, FILE *stream, int smallMode, int verbosity, int forceOverwrite, int noisy);
extern int   verus_testStream(FILE *zStream, int smallMode, int verbosity, int noisy);
extern int   verus_notAStandardFile(const char *name);
extern int   verus_countHardLinks(const char *name);
extern FILE *verus_fopen_output_safely(const char *name, const char *mode);
extern int   verus_compress_file(const char *name, int blockSize100k, int keepInputFiles, int forceOverwrite, int noisy);
extern int   verus_uncompress_file(const char *name, int smallMode, int keepInputFiles, int forceOverwrite, int noisy);
extern int   verus_testf_file(const char *name, int smallMode, int noisy);

static const char *g_c_bzip2 = NULL;
static char g_tmpdir[256];
static int g_failures = 0;

static int count_open_fds(void) {
    DIR *d = opendir("/proc/self/fd");
    if (!d) return -1;
    int n = 0;
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (de->d_name[0] != '.') n++;
    }
    closedir(d);
    return n;
}

static int run_c_bzip2(const char *flag, const char *in_path, const char *out_path) {
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(2); }
    if (pid == 0) {
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0) {
            dup2(devnull, STDERR_FILENO);
            if (!out_path) dup2(devnull, STDOUT_FILENO);
            close(devnull);
        }
        if (out_path) {
            int outfd = open(out_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
            if (outfd < 0) _exit(126);
            dup2(outfd, STDOUT_FILENO);
            close(outfd);
        }
        execl(g_c_bzip2, "bzip2", flag, in_path, (char *)NULL);
        _exit(127);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) { perror("waitpid"); exit(2); }
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    return -1;
}

static int files_equal(const char *p1, const char *p2) {
    FILE *f1 = fopen(p1, "rb");
    FILE *f2 = fopen(p2, "rb");
    if (!f1 || !f2) {
        if (f1) fclose(f1);
        if (f2) fclose(f2);
        return 0;
    }
    unsigned char b1[4096], b2[4096];
    int eq = 1;
    for (;;) {
        size_t n1 = fread(b1, 1, sizeof(b1), f1);
        size_t n2 = fread(b2, 1, sizeof(b2), f2);
        if (n1 != n2 || (n1 > 0 && memcmp(b1, b2, n1) != 0)) {
            eq = 0;
            break;
        }
        if (n1 == 0) break;
    }
    fclose(f1);
    fclose(f2);
    return eq;
}

static void write_file(const char *path, const void *data, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) { perror(path); exit(2); }
    if (len > 0 && fwrite(data, 1, len, f) != len) { perror("fwrite"); exit(2); }
    fclose(f);
}

static void test_compress_one(const char *path, int bs100k) {
    char c_out[512], v_out[512];
    snprintf(c_out, sizeof(c_out), "%s/c.bz2", g_tmpdir);
    snprintf(v_out, sizeof(v_out), "%s/v.bz2", g_tmpdir);

    char flag[16];
    snprintf(flag, sizeof(flag), "-%dc", bs100k);
    int rc = run_c_bzip2(flag, path, c_out);
    if (rc != 0) {
        fprintf(stderr, "FAIL: C bzip2 %s %s returned %d\n", flag, path, rc);
        g_failures++;
        return;
    }

    FILE *fin = fopen(path, "rb");
    FILE *fout = fopen(v_out, "wb");
    if (!fin || !fout) { perror("fopen"); exit(2); }
    /* verus_compressStream closes both fin and fout */
    verus_compressStream(fin, fout, bs100k, 0, 30);

    if (!files_equal(c_out, v_out)) {
        fprintf(stderr, "MISMATCH: compressStream(%s, bs=%d)\n", path, bs100k);
        g_failures++;
    }
}

static void test_decompress_and_test_one(const char *path, int check_uncompress) {
    char c_out[512], v_out[512];
    snprintf(c_out, sizeof(c_out), "%s/c.dec", g_tmpdir);
    snprintf(v_out, sizeof(v_out), "%s/v.dec", g_tmpdir);

    /* 1. Compare testStream vs C bzip2 -t */
    int c_t = run_c_bzip2("-tq", path, NULL);
    int c_ok = (c_t == 0) ? 1 : 0;

    FILE *fin = fopen(path, "rb");
    if (!fin) { perror(path); exit(2); }
    /* verus_testStream closes fin on all paths (patches/cli-0003) */
    int v_ok = verus_testStream(fin, 0, 0, 0);

    if (c_ok != v_ok) {
        fprintf(stderr, "MISMATCH: testStream(%s): C=%d (rc=%d) Verus=%d\n",
                path, c_ok, c_t, v_ok);
        g_failures++;
        return;
    }

    /* 2. If valid (or requested), compare uncompressStream vs C bzip2 -dc (normal + small) */
    if (check_uncompress && c_ok) {
        for (int small = 0; small <= 1; small++) {
            int c_d = run_c_bzip2(small ? "-dcsq" : "-dcq", path, c_out);
            FILE *fi = fopen(path, "rb");
            FILE *fo = fopen(v_out, "wb");
            if (!fi || !fo) { perror("fopen"); exit(2); }
            int v_d = verus_uncompressStream(fi, fo, small, 0, 0, 0);
            if ((c_d == 0) != (v_d == 1)) {
                fprintf(stderr, "MISMATCH: uncompressStream(%s, small=%d): C_rc=%d Verus=%d\n",
                        path, small, c_d, v_d);
                g_failures++;
            } else if (v_d == 1 && !files_equal(c_out, v_out)) {
                fprintf(stderr, "MISMATCH: uncompressStream output(%s, small=%d)\n",
                        path, small);
                g_failures++;
            }
        }
    }
}

static void test_cli_0001_forced_copy(void) {
    char in_p[512], c_out[512], v_out[512];
    snprintf(in_p, sizeof(in_p), "%s/plain.txt", g_tmpdir);
    snprintf(c_out, sizeof(c_out), "%s/plain_c.out", g_tmpdir);
    snprintf(v_out, sizeof(v_out), "%s/plain_v.out", g_tmpdir);

    const char *msg = "hello world\nthis is not a bzip2 file\n1234567890\n";
    write_file(in_p, msg, strlen(msg));

    int c_rc = run_c_bzip2("-dcf", in_p, c_out);
    if (c_rc != 0) {
        fprintf(stderr, "FAIL: C bzip2 -dcf returned %d\n", c_rc);
        g_failures++;
    }

    int fd_before = count_open_fds();
    for (int i = 0; i < 10; i++) {
        FILE *fi = fopen(in_p, "rb");
        FILE *fo = fopen(v_out, "wb");
        if (!fi || !fo) { perror("fopen"); exit(2); }
        int ok = verus_uncompressStream(fi, fo, 0, 0, /*forceOverwrite=*/1, 0);
        if (ok != 1 || !files_equal(c_out, v_out) || !files_equal(in_p, v_out)) {
            fprintf(stderr, "MISMATCH: cli-0001 forced copy iter %d (ok=%d)\n", i, ok);
            g_failures++;
            break;
        }
    }
    /* Also test forceOverwrite=0 on non-bzip2 -> returns 0 and closes both fds */
    for (int i = 0; i < 5; i++) {
        FILE *fi = fopen(in_p, "rb");
        FILE *fo = fopen(v_out, "wb");
        int ok = verus_uncompressStream(fi, fo, 0, 0, /*forceOverwrite=*/0, 0);
        if (ok != 0) {
            fprintf(stderr, "MISMATCH: non-bzip2 without -f returned %d\n", ok);
            g_failures++;
            break;
        }
    }
    int fd_after = count_open_fds();
    if (fd_before != fd_after) {
        fprintf(stderr, "FD LEAK in cli-0001: before=%d after=%d\n", fd_before, fd_after);
        g_failures++;
    }
}

static void test_cli_0002_helpers_and_driver(void) {
    char reg_p[512], link_p[512], sym_p[512], miss_p[512], safe_p[512], dir_p[512];
    snprintf(reg_p, sizeof(reg_p), "%s/reg.dat", g_tmpdir);
    snprintf(link_p, sizeof(link_p), "%s/reg_hardlink.dat", g_tmpdir);
    snprintf(sym_p, sizeof(sym_p), "%s/reg_symlink.dat", g_tmpdir);
    snprintf(miss_p, sizeof(miss_p), "%s/does_not_exist.dat", g_tmpdir);
    snprintf(safe_p, sizeof(safe_p), "%s/safe_out.dat", g_tmpdir);
    snprintf(dir_p, sizeof(dir_p), "%s/subdir", g_tmpdir);

    write_file(reg_p, "regular file content for cli-0002 test\n", 39);
    mkdir(dir_p, 0700);
    if (symlink(reg_p, sym_p) != 0) { perror("symlink"); exit(2); }

    /* notAStandardFile */
    if (verus_notAStandardFile(reg_p) != 0) {
        fprintf(stderr, "MISMATCH: notAStandardFile(regular) != 0\n"); g_failures++;
    }
    if (verus_notAStandardFile(dir_p) != 1) {
        fprintf(stderr, "MISMATCH: notAStandardFile(dir) != 1\n"); g_failures++;
    }
    if (verus_notAStandardFile(sym_p) != 1) {
        fprintf(stderr, "MISMATCH: notAStandardFile(symlink) != 1\n"); g_failures++;
    }
    if (verus_notAStandardFile(miss_p) != 1) {
        fprintf(stderr, "MISMATCH: notAStandardFile(missing) != 1\n"); g_failures++;
    }

    /* countHardLinks */
    if (verus_countHardLinks(reg_p) != 0) {
        fprintf(stderr, "MISMATCH: countHardLinks(1 link) != 0\n"); g_failures++;
    }
    if (verus_countHardLinks(miss_p) != 0) {
        fprintf(stderr, "MISMATCH: countHardLinks(missing) != 0\n"); g_failures++;
    }
    if (link(reg_p, link_p) != 0) { perror("link"); exit(2); }
    if (verus_countHardLinks(reg_p) != 1) {
        fprintf(stderr, "MISMATCH: countHardLinks(2 links) != 1\n"); g_failures++;
    }
    unlink(link_p);

    /* fopen_output_safely */
    FILE *sf = verus_fopen_output_safely(safe_p, "wb");
    if (!sf) {
        fprintf(stderr, "FAIL: fopen_output_safely(fresh) returned NULL\n"); g_failures++;
    } else {
        struct stat st;
        if (stat(safe_p, &st) != 0 || (st.st_mode & 0777) != 0600) {
            fprintf(stderr, "MISMATCH: fopen_output_safely mode=%o expected 0600\n",
                    (unsigned)(st.st_mode & 0777));
            g_failures++;
        }
        fclose(sf);
        /* Second call on existing file must fail due to O_EXCL */
        FILE *sf2 = verus_fopen_output_safely(safe_p, "wb");
        if (sf2 != NULL) {
            fprintf(stderr, "FAIL: fopen_output_safely(existing) succeeded!\n");
            fclose(sf2);
            g_failures++;
        }
    }

    /* Top-level driver on missing file & directory (patches/cli-0002) */
    if (verus_compress_file(miss_p, 1, 1, 0, 0) != 1) {
        fprintf(stderr, "MISMATCH: compress(missing) != 1\n"); g_failures++;
    }
    if (verus_uncompress_file(miss_p, 0, 1, 0, 0) != 1) {
        fprintf(stderr, "MISMATCH: uncompress(missing) != 1\n"); g_failures++;
    }
    if (verus_testf_file(miss_p, 0, 0) != 1) {
        fprintf(stderr, "MISMATCH: testf(missing) != 1\n"); g_failures++;
    }
    if (verus_compress_file(dir_p, 1, 1, 0, 0) != 1) {
        fprintf(stderr, "MISMATCH: compress(dir) != 1\n"); g_failures++;
    }
    if (verus_testf_file(dir_p, 0, 0) != 1) {
        fprintf(stderr, "MISMATCH: testf(dir) != 1\n"); g_failures++;
    }

    /* Full F2F roundtrip: compress -> testf -> uncompress */
    char rt_p[512], rt_bz2[512], rt_orig[512];
    snprintf(rt_p, sizeof(rt_p), "%s/roundtrip.txt", g_tmpdir);
    snprintf(rt_bz2, sizeof(rt_bz2), "%s/roundtrip.txt.bz2", g_tmpdir);
    snprintf(rt_orig, sizeof(rt_orig), "%s/roundtrip.orig", g_tmpdir);
    const char *rt_data = "The quick brown fox jumps over the lazy dog.\n";
    write_file(rt_p, rt_data, strlen(rt_data));
    write_file(rt_orig, rt_data, strlen(rt_data));

    if (verus_compress_file(rt_p, 1, /*keep=*/0, /*force=*/0, 0) != 0) {
        fprintf(stderr, "FAIL: verus_compress_file(roundtrip)\n"); g_failures++;
    }
    if (verus_testf_file(rt_bz2, 0, 0) != 0) {
        fprintf(stderr, "FAIL: verus_testf_file(roundtrip.bz2)\n"); g_failures++;
    }
    if (verus_uncompress_file(rt_bz2, 0, /*keep=*/0, /*force=*/0, 0) != 0) {
        fprintf(stderr, "FAIL: verus_uncompress_file(roundtrip.bz2)\n"); g_failures++;
    }
    if (!files_equal(rt_p, rt_orig)) {
        fprintf(stderr, "MISMATCH: F2F roundtrip content differs\n"); g_failures++;
    }
}

static void test_cli_0003_fd_leaks(void) {
    char empty_p[512], empty_bz2[512], trunc_p[512], corrupt_p[512], badmag_p[512], two_p[512];
    snprintf(empty_p, sizeof(empty_p), "%s/empty.in", g_tmpdir);
    snprintf(empty_bz2, sizeof(empty_bz2), "%s/empty.bz2", g_tmpdir);
    snprintf(trunc_p, sizeof(trunc_p), "%s/truncated.bz2", g_tmpdir);
    snprintf(corrupt_p, sizeof(corrupt_p), "%s/corrupt.bz2", g_tmpdir);
    snprintf(badmag_p, sizeof(badmag_p), "%s/badmagic.bz2", g_tmpdir);
    snprintf(two_p, sizeof(two_p), "%s/two.bz2", g_tmpdir);

    write_file(empty_p, "", 0);
    if (run_c_bzip2("-c", empty_p, empty_bz2) != 0) {
        fprintf(stderr, "FAIL: creating empty.bz2\n"); g_failures++; return;
    }

    /* Read empty.bz2 */
    FILE *fe = fopen(empty_bz2, "rb");
    unsigned char ebuf[64];
    size_t elen = fread(ebuf, 1, sizeof(ebuf), fe);
    fclose(fe);

    write_file(trunc_p, ebuf, elen >= 5 ? 5 : elen);
    write_file(corrupt_p, "BZh90", 5);
    write_file(badmag_p, "notbz2data", 10);

    /* two.bz2 = concatenated empty streams (tests counters-0003 firstStream) */
    FILE *ft = fopen(two_p, "wb");
    fwrite(ebuf, 1, elen, ft);
    fwrite(ebuf, 1, elen, ft);
    fclose(ft);

    int fd_before = count_open_fds();
    for (int i = 0; i < 20; i++) {
        FILE *f1 = fopen(trunc_p, "rb");
        int r1 = verus_testStream(f1, 0, 0, 0);
        FILE *f2 = fopen(corrupt_p, "rb");
        int r2 = verus_testStream(f2, 0, 0, 0);
        FILE *f3 = fopen(badmag_p, "rb");
        int r3 = verus_testStream(f3, 0, 0, 0);
        FILE *f4 = fopen(two_p, "rb");
        int r4 = verus_testStream(f4, 0, 0, 0);
        if (r1 != 0 || r2 != 0 || r3 != 0 || r4 != 1) {
            fprintf(stderr, "MISMATCH: cli-0003 iter %d: r1=%d r2=%d r3=%d r4=%d\n",
                    i, r1, r2, r3, r4);
            g_failures++;
            break;
        }
    }
    int fd_after = count_open_fds();
    if (fd_before != fd_after) {
        fprintf(stderr, "FD LEAK in cli-0003: before=%d after=%d\n", fd_before, fd_after);
        g_failures++;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <c-bzip2-bin> [corpus-c-dir] [corpus-d-dir]\n", argv[0]);
        return 2;
    }
    g_c_bzip2 = argv[1];
    snprintf(g_tmpdir, sizeof(g_tmpdir), "build/tmp/cli_io_diff_%d", (int)getpid());
    mkdir(g_tmpdir, 0700);

    /* Redirect stderr to /dev/null during noisy negative tests? Keep stdout for summary! */
    int fd_start = count_open_fds();

    /* 1. Samples */
    const char *refs[] = { "bzip2/sample1.ref", "bzip2/sample2.ref", "bzip2/sample3.ref" };
    const char *bz2s[] = { "bzip2/sample1.bz2", "bzip2/sample2.bz2", "bzip2/sample3.bz2" };
    for (int i = 0; i < 3; i++) {
        test_compress_one(refs[i], 1);
        test_compress_one(refs[i], 9);
        test_decompress_and_test_one(bz2s[i], 1);
    }

    /* 2. Corpus C (compress) */
    int n_c = 0;
    if (argc >= 3) {
        DIR *d = opendir(argv[2]);
        if (!d) { perror(argv[2]); return 2; }
        struct dirent *de;
        while ((de = readdir(d)) != NULL) {
            if (de->d_name[0] == '.') continue;
            char p[512];
            snprintf(p, sizeof(p), "%s/%s", argv[2], de->d_name);
            test_compress_one(p, 1);
            n_c++;
        }
        closedir(d);
    }

    /* 3. Corpus D (test + decompress) */
    int n_d = 0;
    if (argc >= 4) {
        DIR *d = opendir(argv[3]);
        if (!d) { perror(argv[3]); return 2; }
        struct dirent *de;
        while ((de = readdir(d)) != NULL) {
            if (de->d_name[0] == '.') continue;
            char p[512];
            snprintf(p, sizeof(p), "%s/%s", argv[3], de->d_name);
            test_decompress_and_test_one(p, 1);
            n_d++;
        }
        closedir(d);
    }

    /* 4. Patch-specific regression tests */
    test_cli_0001_forced_copy();
    test_cli_0002_helpers_and_driver();
    test_cli_0003_fd_leaks();

    int fd_end = count_open_fds();
    if (fd_start != fd_end) {
        fprintf(stderr, "OVERALL FD LEAK: start=%d end=%d\n", fd_start, fd_end);
        g_failures++;
    }

    printf("cli_io diff test: samples=3, corpus_c=%d, corpus_d=%d, cli-0001/0002/0003=OK, fds=%d->%d, failures=%d\n",
           n_c, n_d, fd_start, fd_end, g_failures);
    return g_failures == 0 ? 0 : 1;
}
