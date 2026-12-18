/* Differential test: Verus cli_util vs C build/lab/src/bzip2.c.
 * Tests: uInt64_from_UInt32s, uInt64_to_double, uInt64_isZero, uInt64_qrm10,
 *        uInt64_toAscii, copyFileName, containsDubiousChars, hasSuffix,
 *        mapSuffix, addFlagsFromEnvVar, snocString, setExit, parse_cli_flags.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/wait.h>

/* Include bzip2.c directly so we can call its static utility functions. */
#define main bzip2_c_main
#include "bzip2.c"
#undef main

/* Verus extern "C" declarations */
typedef struct {
    int32_t op_mode;
    int32_t src_mode;
    int32_t verbosity;
    int32_t block_size_100k;
    int32_t work_factor;
    uint8_t keep_input_files;
    uint8_t small_mode;
    uint8_t force_overwrite;
    uint8_t noisy;
    int32_t num_file_names;
    int32_t longest_file_name;
    uint8_t show_license;
    uint8_t redundant_best;
    uint8_t redundant_fast;
} CliConfig;

extern void     verus_uInt64_from_UInt32s(UInt64 *n, uint32_t lo32, uint32_t hi32);
extern double   verus_uInt64_to_double(const UInt64 *n);
extern uint64_t verus_uInt64_to_u64(const UInt64 *n);
extern uint8_t  verus_uInt64_isZero(const UInt64 *n);
extern int32_t  verus_uInt64_qrm10(UInt64 *n);
extern void     verus_uInt64_toAscii(char *outbuf, const UInt64 *n);
extern uint8_t  verus_copyFileName_checked(char *to, const char *from);
extern void     verus_copyFileName(char *to, const char *from, int32_t *exit_value);
extern uint8_t  verus_containsDubiousChars(const char *name);
extern uint8_t  verus_hasSuffix(const char *s, const char *suffix);
extern uint8_t  verus_mapSuffix(char *name, const char *oldSuffix, const char *newSuffix);
extern Cell    *verus_snocString(Cell *root, const char *name);
extern void     verus_addFlagsFromEnvVar(Cell **argList, const char *varName);
extern void     verus_freeCellList(Cell *root);
extern void     verus_setExit(int32_t *exit_value, int32_t v);
extern int32_t  verus_parse_cli_flags(Cell *arg_list, const char *prog_name, CliConfig *out_cfg);

static int g_checks = 0;
static int g_mismatches = 0;

#define CHECK(cond, fmt, ...) do { \
    g_checks++; \
    if (!(cond)) { \
        g_mismatches++; \
        fprintf(stderr, "MISMATCH: " fmt "\n", ##__VA_ARGS__); \
    } \
} while (0)

static void free_c_list(Cell *root) {
    while (root != NULL) {
        Cell *next = root->link;
        free(root->name);
        free(root);
        root = next;
    }
}

/* --- 1. UInt64 tests --- */
static void test_uint64_case(uint32_t lo, uint32_t hi) {
    UInt64 c_n, v_n;
    memset(&c_n, 0xCC, sizeof(c_n));
    memset(&v_n, 0xCC, sizeof(v_n));

    uInt64_from_UInt32s(&c_n, lo, hi);
    verus_uInt64_from_UInt32s(&v_n, lo, hi);
    CHECK(memcmp(&c_n, &v_n, sizeof(UInt64)) == 0,
          "uInt64_from_UInt32s(%u, %u) bytes differ", lo, hi);

    uint64_t expected_u64 = ((uint64_t)hi << 32) | (uint64_t)lo;
    CHECK(verus_uInt64_to_u64(&v_n) == expected_u64,
          "uInt64_to_u64(%u, %u) mismatch", lo, hi);

    double c_d = uInt64_to_double(&c_n);
    double v_d = verus_uInt64_to_double(&v_n);
    CHECK(c_d == v_d, "uInt64_to_double(%u, %u): c=%f v=%f", lo, hi, c_d, v_d);

    Bool c_z = uInt64_isZero(&c_n);
    uint8_t v_z = verus_uInt64_isZero(&v_n);
    CHECK((c_z != 0) == (v_z != 0),
          "uInt64_isZero(%u, %u): c=%d v=%d", lo, hi, (int)c_z, (int)v_z);

    char c_buf[32], v_buf[32];
    memset(c_buf, 0x55, sizeof(c_buf));
    memset(v_buf, 0x55, sizeof(v_buf));
    uInt64_toAscii(c_buf, &c_n);
    verus_uInt64_toAscii(v_buf, &v_n);
    CHECK(strcmp(c_buf, v_buf) == 0,
          "uInt64_toAscii(%u, %u): c='%s' v='%s'", lo, hi, c_buf, v_buf);

    /* Repeated qrm10 until zero */
    UInt64 c_cur = c_n, v_cur = v_n;
    int steps = 0;
    do {
        Int32 c_r = uInt64_qrm10(&c_cur);
        int32_t v_r = verus_uInt64_qrm10(&v_cur);
        CHECK(c_r == v_r && memcmp(&c_cur, &v_cur, sizeof(UInt64)) == 0,
              "uInt64_qrm10(%u, %u) step %d: c_r=%d v_r=%d", lo, hi, steps, (int)c_r, (int)v_r);
        Bool cz2 = uInt64_isZero(&c_cur);
        uint8_t vz2 = verus_uInt64_isZero(&v_cur);
        CHECK((cz2 != 0) == (vz2 != 0),
              "uInt64_isZero after qrm10(%u, %u) step %d", lo, hi, steps);
        steps++;
    } while (!uInt64_isZero(&c_cur) && steps < 25);
}

static void test_uint64_all(void) {
    uint64_t edges[] = {
        0ULL, 1ULL, 2ULL, 9ULL, 10ULL, 11ULL, 99ULL, 100ULL, 255ULL, 256ULL,
        999ULL, 1000ULL, 65535ULL, 65536ULL,
        0x7FFFFFFFULL, 0x80000000ULL, 0xFFFFFFFFULL,
        0x100000000ULL, 0x100000001ULL,
        0x7FFFFFFFFFFFFFFFULL, 0x8000000000000000ULL,
        0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL
    };
    size_t i;
    for (i = 0; i < sizeof(edges) / sizeof(edges[0]); i++) {
        test_uint64_case((uint32_t)(edges[i] & 0xFFFFFFFFULL),
                         (uint32_t)(edges[i] >> 32));
    }
    /* Powers of 10 and neighbors */
    uint64_t p10 = 1;
    for (i = 0; i <= 19; i++) {
        test_uint64_case((uint32_t)p10, (uint32_t)(p10 >> 32));
        if (p10 > 0) {
            uint64_t m1 = p10 - 1;
            test_uint64_case((uint32_t)m1, (uint32_t)(m1 >> 32));
        }
        uint64_t p1 = p10 + 1;
        test_uint64_case((uint32_t)p1, (uint32_t)(p1 >> 32));
        if (i < 19) p10 *= 10;
    }
    /* Pseudo-random values */
    uint64_t rng = 0x123456789ABCDEF0ULL;
    for (i = 0; i < 500; i++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        test_uint64_case((uint32_t)rng, (uint32_t)(rng >> 32));
    }
}

/* --- 2. copyFileName tests --- */
static int run_exit_in_child(int use_verus, const char *from, int init_exit) {
    pid_t pid = fork();
    if (pid == 0) {
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0) {
            dup2(devnull, STDERR_FILENO);
            close(devnull);
        }
        char buf[FILE_NAME_LEN];
        if (use_verus) {
            int32_t ev = init_exit;
            verus_copyFileName(buf, from, &ev);
        } else {
            exitValue = init_exit;
            copyFileName(buf, (Char *)from);
        }
        _exit(99);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

static void test_copyFileName_all(void) {
    const char *shorts[] = {
        "", "a", "foo.txt", "(stdin)", "(stdout)", "/usr/local/bin/bzip2",
        "file with spaces.tar.bz2"
    };
    size_t i;
    for (i = 0; i < sizeof(shorts) / sizeof(shorts[0]); i++) {
        char c_to[FILE_NAME_LEN], v_to[FILE_NAME_LEN];
        memset(c_to, 0xAA, sizeof(c_to));
        memset(v_to, 0xAA, sizeof(v_to));
        copyFileName(c_to, (Char *)shorts[i]);
        uint8_t ok = verus_copyFileName_checked(v_to, shorts[i]);
        CHECK(ok == 1, "copyFileName_checked('%s') returned 0", shorts[i]);
        CHECK(memcmp(c_to, v_to, FILE_NAME_LEN) == 0,
              "copyFileName('%s') buffer bytes differ", shorts[i]);
    }

    /* Exact boundary lengths: 1022, 1023, 1024 */
    size_t valid_lens[] = { 1022, 1023, 1024 };
    for (i = 0; i < sizeof(valid_lens) / sizeof(valid_lens[0]); i++) {
        size_t L = valid_lens[i];
        char *src = (char *)malloc(L + 1);
        memset(src, 'x', L);
        src[L] = '\0';
        char c_to[FILE_NAME_LEN], v_to[FILE_NAME_LEN];
        memset(c_to, 0xAA, sizeof(c_to));
        memset(v_to, 0xAA, sizeof(v_to));
        copyFileName(c_to, src);
        uint8_t ok = verus_copyFileName_checked(v_to, src);
        CHECK(ok == 1, "copyFileName_checked(len=%zu) returned 0", L);
        CHECK(memcmp(c_to, v_to, FILE_NAME_LEN) == 0,
              "copyFileName(len=%zu) buffer bytes differ", L);
        free(src);
    }

    /* Overlong filenames: 1025, 1033, 1034, 1035, 2048 */
    size_t bad_lens[] = { 1025, 1033, 1034, 1035, 2048 };
    for (i = 0; i < sizeof(bad_lens) / sizeof(bad_lens[0]); i++) {
        size_t L = bad_lens[i];
        char *src = (char *)malloc(L + 1);
        memset(src, 'y', L);
        src[L] = '\0';
        char v_to[FILE_NAME_LEN], sentinel[FILE_NAME_LEN];
        memset(v_to, 0xBB, sizeof(v_to));
        memset(sentinel, 0xBB, sizeof(sentinel));
        uint8_t ok = verus_copyFileName_checked(v_to, src);
        CHECK(ok == 0, "copyFileName_checked(len=%zu) should return 0", L);
        CHECK(memcmp(v_to, sentinel, FILE_NAME_LEN) == 0,
              "copyFileName_checked(len=%zu) modified buffer on failure", L);

        int c_rc0 = run_exit_in_child(0, src, 0);
        int v_rc0 = run_exit_in_child(1, src, 0);
        CHECK(c_rc0 == 1 && v_rc0 == 1,
              "copyFileName exit(init=0, len=%zu): c=%d v=%d", L, c_rc0, v_rc0);

        int c_rc2 = run_exit_in_child(0, src, 2);
        int v_rc2 = run_exit_in_child(1, src, 2);
        CHECK(c_rc2 == 2 && v_rc2 == 2,
              "copyFileName exit(init=2, len=%zu): c=%d v=%d", L, c_rc2, v_rc2);
        free(src);
    }
}

/* --- 3. containsDubiousChars tests --- */
static void test_containsDubiousChars_all(void) {
    const char *names[] = {
        "", "a", "normal.txt", "foo*bar", "what?ever", "a*b?c",
        "/tmp/dir/file[1].bz2", "*", "?"
    };
    size_t i;
    for (i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
        Bool c_r = containsDubiousChars((Char *)names[i]);
        uint8_t v_r = verus_containsDubiousChars(names[i]);
        CHECK((c_r != 0) == (v_r != 0),
              "containsDubiousChars('%s'): c=%d v=%d", names[i], (int)c_r, (int)v_r);
    }
}

/* --- 4. hasSuffix & mapSuffix tests --- */
static void test_suffix_all(void) {
    const char *names[] = {
        "", "a", ".bz", ".bz2", ".tbz", ".tbz2",
        "foo.bz2", "foo.bz", "foo.tbz2", "foo.tbz",
        "foo.BZ2", "foo.bz2.txt", "archive.tar.bz2",
        "no_suffix", "almost.tbz3", ".tar"
    };
    const char *sufs[] = { ".bz2", ".bz", ".tbz2", ".tbz", "", ".tar", ".out" };
    size_t i, j;

    for (i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
        for (j = 0; j < sizeof(sufs) / sizeof(sufs[0]); j++) {
            Bool c_r = hasSuffix((Char *)names[i], sufs[j]);
            uint8_t v_r = verus_hasSuffix(names[i], sufs[j]);
            CHECK((c_r != 0) == (v_r != 0),
                  "hasSuffix('%s', '%s'): c=%d v=%d", names[i], sufs[j], (int)c_r, (int)v_r);
        }
    }

    /* mapSuffix with all BZ_N_SUFFIX_PAIRS */
    for (i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
        for (j = 0; j < BZ_N_SUFFIX_PAIRS; j++) {
            char c_buf[FILE_NAME_LEN], v_buf[FILE_NAME_LEN];
            memset(c_buf, 0, sizeof(c_buf));
            memset(v_buf, 0, sizeof(v_buf));
            strcpy(c_buf, names[i]);
            strcpy(v_buf, names[i]);
            Bool c_r = mapSuffix(c_buf, zSuffix[j], unzSuffix[j]);
            uint8_t v_r = verus_mapSuffix(v_buf, zSuffix[j], unzSuffix[j]);
            CHECK((c_r != 0) == (v_r != 0) && strcmp(c_buf, v_buf) == 0,
                  "mapSuffix('%s', '%s', '%s'): c=(%d,'%s') v=(%d,'%s')",
                  names[i], zSuffix[j], unzSuffix[j], (int)c_r, c_buf, (int)v_r, v_buf);
        }
    }

    /* mapSuffix with max-length 1024-byte filenames ending in each zSuffix */
    for (j = 0; j < BZ_N_SUFFIX_PAIRS; j++) {
        char c_buf[FILE_NAME_LEN], v_buf[FILE_NAME_LEN];
        memset(c_buf, 0, sizeof(c_buf));
        memset(v_buf, 0, sizeof(v_buf));
        size_t slen = strlen(zSuffix[j]);
        size_t stem = 1024 - slen;
        memset(c_buf, 'a', stem);
        strcpy(c_buf + stem, zSuffix[j]);
        strcpy(v_buf, c_buf);

        Bool c_h = hasSuffix(c_buf, zSuffix[j]);
        uint8_t v_h = verus_hasSuffix(v_buf, zSuffix[j]);
        CHECK(c_h == True && v_h == 1, "hasSuffix(1024-byte, '%s')", zSuffix[j]);

        Bool c_m = mapSuffix(c_buf, zSuffix[j], unzSuffix[j]);
        uint8_t v_m = verus_mapSuffix(v_buf, zSuffix[j], unzSuffix[j]);
        CHECK(c_m == True && v_m == 1 && strcmp(c_buf, v_buf) == 0,
              "mapSuffix(1024-byte, '%s' -> '%s')", zSuffix[j], unzSuffix[j]);
    }

    /* mapSuffix where newSuffix is longer than oldSuffix */
    {
        char c_buf[FILE_NAME_LEN], v_buf[FILE_NAME_LEN];
        memset(c_buf, 0, sizeof(c_buf));
        memset(v_buf, 0, sizeof(v_buf));
        strcpy(c_buf, "hello.a");
        strcpy(v_buf, "hello.a");
        Bool c_m = mapSuffix(c_buf, ".a", ".longer");
        uint8_t v_m = verus_mapSuffix(v_buf, ".a", ".longer");
        CHECK(c_m == True && v_m == 1 && strcmp(c_buf, v_buf) == 0,
              "mapSuffix grow: c='%s' v='%s'", c_buf, v_buf);
    }
}

/* --- 5. addFlagsFromEnvVar & Cell linked-list tests --- */
static void compare_cell_lists(const char *label, Cell *c_list, Cell *v_list) {
    int idx = 0;
    while (c_list != NULL && v_list != NULL) {
        CHECK(strcmp(c_list->name, v_list->name) == 0,
              "addFlagsFromEnvVar(%s) node %d: c='%s' v='%s'",
              label, idx, c_list->name, v_list->name);
        c_list = c_list->link;
        v_list = v_list->link;
        idx++;
    }
    CHECK(c_list == NULL && v_list == NULL,
          "addFlagsFromEnvVar(%s) list lengths differ at node %d", label, idx);
}

static void test_env_case(const char *label, const char *val, int unset_var) {
    const char *var = "BZIP2_DIFF_TEST_VAR";
    if (unset_var) {
        unsetenv(var);
    } else {
        setenv(var, val, 1);
    }
    Cell *c_list = NULL;
    Cell *v_list = NULL;
    addFlagsFromEnvVar(&c_list, (Char *)var);
    verus_addFlagsFromEnvVar(&v_list, var);
    compare_cell_lists(label, c_list, v_list);

    /* Append a second time onto the non-empty list */
    addFlagsFromEnvVar(&c_list, (Char *)var);
    verus_addFlagsFromEnvVar(&v_list, var);
    compare_cell_lists(label, c_list, v_list);

    free_c_list(c_list);
    verus_freeCellList(v_list);
}

static void test_env_all(void) {
    test_env_case("unset", NULL, 1);
    test_env_case("empty", "", 0);
    test_env_case("spaces_only", "   \t\n\v\f\r   ", 0);
    test_env_case("single", "-9", 0);
    test_env_case("leading_trailing", "  -v  ", 0);
    test_env_case("multi_ws", "  -v\t--fast\n-k\r\n--keep\v-f\f--best  ", 0);
    test_env_case("dashdash", "-d -- -not-a-flag file.bz2", 0);

    /* Long tokens: exact 1024, 1025, 1034, 1500 + trailing tokens */
    size_t tok_lens[] = { 1024, 1025, 1034, 1500 };
    size_t i;
    for (i = 0; i < sizeof(tok_lens) / sizeof(tok_lens[0]); i++) {
        size_t L = tok_lens[i];
        char *buf = (char *)malloc(L + 64);
        memset(buf, 'A', L);
        strcpy(buf + L, "  -v\t--fast  ");
        char label[64];
        snprintf(label, sizeof(label), "long_tok_%zu", L);
        test_env_case(label, buf, 0);
        free(buf);
    }
}

/* --- 6. setExit & parse_cli_flags tests --- */
static void test_setExit_and_flags(void) {
    int pairs[][2] = {
        {0, 0}, {0, 1}, {1, 0}, {1, 2}, {2, 1}, {2, 3}, {3, 1}
    };
    size_t i;
    for (i = 0; i < sizeof(pairs) / sizeof(pairs[0]); i++) {
        exitValue = pairs[i][0];
        setExit(pairs[i][1]);
        int32_t v_ev = pairs[i][0];
        verus_setExit(&v_ev, pairs[i][1]);
        CHECK(exitValue == v_ev,
              "setExit(%d, %d): c=%d v=%d", pairs[i][0], pairs[i][1], exitValue, v_ev);
    }

    /* parse_cli_flags: bunzip2 default */
    {
        Cell *args = NULL;
        args = verus_snocString(args, "foo.bz2");
        CliConfig cfg;
        int32_t rc = verus_parse_cli_flags(args, "bunzip2", &cfg);
        CHECK(rc == 0 && cfg.op_mode == OM_UNZ && cfg.src_mode == SM_F2F
              && cfg.block_size_100k == 0 && cfg.num_file_names == 1,
              "parse_cli_flags(bunzip2 foo.bz2)");
        verus_freeCellList(args);
    }
    /* parse_cli_flags: bzcat default */
    {
        Cell *args = NULL;
        args = verus_snocString(args, "foo.bz2");
        CliConfig cfg;
        int32_t rc = verus_parse_cli_flags(args, "bzcat", &cfg);
        CHECK(rc == 0 && cfg.op_mode == OM_UNZ && cfg.src_mode == SM_F2O
              && cfg.block_size_100k == 0 && cfg.num_file_names == 1,
              "parse_cli_flags(bzcat foo.bz2)");
        verus_freeCellList(args);
    }
    /* parse_cli_flags: -vvvvvv -s -9 -k -f -- -weirdfile */
    {
        Cell *args = NULL;
        args = verus_snocString(args, "-vvvvvvskf9");
        args = verus_snocString(args, "--");
        args = verus_snocString(args, "-weirdfile");
        CliConfig cfg;
        int32_t rc = verus_parse_cli_flags(args, "bzip2", &cfg);
        CHECK(rc == 0 && cfg.op_mode == OM_Z && cfg.src_mode == SM_F2F
              && cfg.verbosity == 4 && cfg.small_mode == 1 && cfg.block_size_100k == 2
              && cfg.keep_input_files == 1 && cfg.force_overwrite == 1
              && cfg.num_file_names == 1 && cfg.longest_file_name == 10,
              "parse_cli_flags(-vvvvvvskf9 -- -weirdfile)");
        verus_freeCellList(args);
    }
    /* parse_cli_flags: -t -c conflict */
    {
        Cell *args = NULL;
        args = verus_snocString(args, "-tc");
        CliConfig cfg;
        int32_t rc = verus_parse_cli_flags(args, "bzip2", &cfg);
        CHECK(rc == 3, "parse_cli_flags(-tc) expected ConflictCT(3), got %d", rc);
        verus_freeCellList(args);
    }
    /* parse_cli_flags: --help */
    {
        Cell *args = NULL;
        args = verus_snocString(args, "--help");
        CliConfig cfg;
        int32_t rc = verus_parse_cli_flags(args, "bzip2", &cfg);
        CHECK(rc == 1, "parse_cli_flags(--help) expected Help(1), got %d", rc);
        verus_freeCellList(args);
    }
    /* parse_cli_flags: bad long flag */
    {
        Cell *args = NULL;
        args = verus_snocString(args, "--bogus");
        CliConfig cfg;
        int32_t rc = verus_parse_cli_flags(args, "bzip2", &cfg);
        CHECK(rc == 2, "parse_cli_flags(--bogus) expected BadFlag(2), got %d", rc);
        verus_freeCellList(args);
    }
}

int main(void) {
    test_uint64_all();
    test_copyFileName_all();
    test_containsDubiousChars_all();
    test_suffix_all();
    test_env_all();
    test_setExit_and_flags();

    printf("cli_util differential tests: %d checks, %d mismatches\n", g_checks, g_mismatches);
    return g_mismatches == 0 ? 0 : 1;
}
