/* Differential test of BZ2_hbMakeCodeLengths, BZ2_hbAssignCodes, and
   BZ2_hbCreateDecodeTables (huffman.c) against their Verus translation
   (verus/huffman, built into a static library).

   huffman.c is included below with its three functions renamed C_*; this file
   defines BZ2_hbMakeCodeLengths, BZ2_hbAssignCodes, and
   BZ2_hbCreateDecodeTables in their place, so the real compressor and
   decompressor (compress.c, decompress.c, bzlib.c, linked as usual) call
   them. Each call copies the arguments (258 cells each, as s->len[t],
   s->rfreq[t], s->code[t], s->limit[t], s->base[t], s->perm[t]), runs the C
   on one copy and verus_* on the other, and compares all 258 cells of every
   array byte for byte, plus the status of the Verus entry (0). The caller
   then goes on with the C results.
   A third copy, count.c (huffman.c with an AssertH that counts), gives the
   number of passes of the outer loop of BZ2_hbMakeCodeLengths and stops a
   call after 1000 passes (reported as a hang).

   Usage:
     diff corpus INPUT...   for each input: the block that the input decodes
                            to (the format of tests/compress/diff.c) and the
                            input itself, compressed with
                            BZ2_bzBuffToBuffCompress and decompressed back
     diff decomp INPUT...   for each input: decompressed with
                            BZ2_bzBuffToBuffDecompress (tests/corpus/d)
     diff gen N SEED        N generated frequency tables and length tables
     diff fix N SEED        the fixed points of the rescaling (every leaf
                            weight 1 or 2: freq[i] in {1, 2}) at the smallest
                            maxLen with alphaSize <= 2^maxLen: all vectors
                            for alphaSize 2..20, N random ones for each
                            alphaSize 21..258
   Prints one summary line per mode (and, with -v before the mode, one line
   per call). */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BZ2_hbMakeCodeLengths C_hbMakeCodeLengths
#define BZ2_hbAssignCodes C_hbAssignCodes
#define BZ2_hbCreateDecodeTables C_hbCreateDecodeTables
#include "huffman.c"
#undef BZ2_hbMakeCodeLengths
#undef BZ2_hbAssignCodes
#undef BZ2_hbCreateDecodeTables

void BZ2_hbMakeCodeLengths ( UChar*, Int32*, Int32, Int32 );
void BZ2_hbAssignCodes ( Int32*, UChar*, Int32, Int32, Int32 );
void BZ2_hbCreateDecodeTables ( Int32*, Int32*, Int32*, UChar*, Int32, Int32, Int32 );
extern int verus_hbMakeCodeLengths ( UChar*, Int32*, Int32, Int32 );
extern int verus_hbAssignCodes ( Int32*, UChar*, Int32, Int32, Int32 );
extern int verus_hbCreateDecodeTables ( Int32*, Int32*, Int32*, UChar*, Int32, Int32, Int32 );

/* count.c */
extern void K_hbMakeCodeLengths ( UChar*, Int32*, Int32, Int32 );
extern long huff_passes;
extern jmp_buf huff_stop;

static int verbose = 0;
static long n_make = 0, n_assign = 0, n_decode = 0, mismatches = 0, rejected = 0, hangs = 0;
static long passes_max = 0, n_limited = 0, n_limited_maxlen20 = 0;
static long len_hist[256];

static void check_make ( UChar* len, Int32* freq, Int32 alphaSize, Int32 maxLen )
{
   UChar lc[258], lv[258], lk[258];
   Int32 fc[258], fv[258], fk[258];
   int r, bad = 0, i;
   memcpy(lc, len, 258); memcpy(lv, len, 258); memcpy(lk, len, 258);
   memcpy(fc, freq, sizeof fc); memcpy(fv, freq, sizeof fv); memcpy(fk, freq, sizeof fk);
   huff_passes = 0;
   if (setjmp(huff_stop) == 0) {
      K_hbMakeCodeLengths(lk, fk, alphaSize, maxLen);
   } else {
      hangs++;
      printf("HANG alphaSize=%d maxLen=%d\n", alphaSize, maxLen);
      return;
   }
   C_hbMakeCodeLengths(lc, fc, alphaSize, maxLen);
   r = verus_hbMakeCodeLengths(lv, fv, alphaSize, maxLen);
   if (r != 0) { rejected++; bad = 1; }
   if (memcmp(lc, lv, 258) || memcmp(fc, fv, sizeof fc) || memcmp(fc, freq, sizeof fc)) bad = 1;
   if (memcmp(lc, lk, 258)) bad = 1;
   if (bad) {
      mismatches++;
      printf("MISMATCH make alphaSize=%d maxLen=%d status=%d\n", alphaSize, maxLen, r);
   }
   n_make++;
   if (huff_passes > passes_max) passes_max = huff_passes;
   if (huff_passes > 1) { n_limited++; if (maxLen == 20) n_limited_maxlen20++; }
   for (i = 0; i < alphaSize; i++) len_hist[lc[i]]++;
   if (verbose) {
      printf("make %d %d passes=%ld:", alphaSize, maxLen, huff_passes);
      for (i = 0; i < alphaSize; i++) printf(" %d", lc[i]);
      printf("\n");
   }
   memcpy(len, lc, 258);
}

static void check_assign ( Int32* code, UChar* length, Int32 minLen, Int32 maxLen,
                           Int32 alphaSize )
{
   Int32 cc[258], cv[258];
   UChar lc[258], lv[258];
   int r, bad = 0, i;
   memcpy(cc, code, sizeof cc); memcpy(cv, code, sizeof cv);
   memcpy(lc, length, 258); memcpy(lv, length, 258);
   C_hbAssignCodes(cc, lc, minLen, maxLen, alphaSize);
   r = verus_hbAssignCodes(cv, lv, minLen, maxLen, alphaSize);
   if (r != 0) { rejected++; bad = 1; }
   if (memcmp(cc, cv, sizeof cc) || memcmp(lc, lv, 258) || memcmp(lc, length, 258)) bad = 1;
   if (bad) {
      mismatches++;
      printf("MISMATCH assign alphaSize=%d minLen=%d maxLen=%d status=%d\n",
             alphaSize, minLen, maxLen, r);
   }
   n_assign++;
   if (verbose) {
      printf("assign %d %d %d:", alphaSize, minLen, maxLen);
      for (i = 0; i < alphaSize; i++) printf(" %d", cc[i]);
      printf("\n");
   }
   memcpy(code, cc, sizeof cc);
}

static void check_decode ( Int32* limit, Int32* base, Int32* perm, UChar* length,
                           Int32 minLen, Int32 maxLen, Int32 alphaSize )
{
   Int32 limc[258], limv[258], basec[258], basev[258], permc[258], permv[258];
   UChar lc[258], lv[258];
   int r, bad = 0, i;
   memcpy(limc, limit, sizeof limc); memcpy(limv, limit, sizeof limv);
   memcpy(basec, base, sizeof basec); memcpy(basev, base, sizeof basev);
   memcpy(permc, perm, sizeof permc); memcpy(permv, perm, sizeof permv);
   memcpy(lc, length, 258); memcpy(lv, length, 258);
   C_hbCreateDecodeTables(limc, basec, permc, lc, minLen, maxLen, alphaSize);
   r = verus_hbCreateDecodeTables(limv, basev, permv, lv, minLen, maxLen, alphaSize);
   if (r != 0) { rejected++; bad = 1; }
   if (memcmp(limc, limv, sizeof limc) || memcmp(basec, basev, sizeof basec) ||
       memcmp(permc, permv, sizeof permc) || memcmp(lc, lv, 258) ||
       memcmp(lc, length, 258)) bad = 1;
   if (bad) {
      mismatches++;
      printf("MISMATCH decode alphaSize=%d minLen=%d maxLen=%d status=%d\n",
             alphaSize, minLen, maxLen, r);
   }
   n_decode++;
   if (verbose) {
      printf("decode %d %d %d:", alphaSize, minLen, maxLen);
      for (i = 0; i < BZ_MAX_CODE_LEN; i++) printf(" %d", limc[i]);
      printf(" |");
      for (i = 0; i < BZ_MAX_CODE_LEN; i++) printf(" %d", basec[i]);
      printf(" |");
      for (i = 0; i < alphaSize; i++) printf(" %d", permc[i]);
      printf("\n");
   }
   memcpy(limit, limc, sizeof limc);
   memcpy(base, basec, sizeof basec);
   memcpy(perm, permc, sizeof permc);
}

void BZ2_hbMakeCodeLengths ( UChar* len, Int32* freq, Int32 alphaSize, Int32 maxLen )
{
   check_make(len, freq, alphaSize, maxLen);
}

void BZ2_hbAssignCodes ( Int32* code, UChar* length, Int32 minLen, Int32 maxLen,
                         Int32 alphaSize )
{
   check_assign(code, length, minLen, maxLen, alphaSize);
}

void BZ2_hbCreateDecodeTables ( Int32* limit, Int32* base, Int32* perm, UChar* length,
                                Int32 minLen, Int32 maxLen, Int32 alphaSize )
{
   check_decode(limit, base, perm, length, minLen, maxLen, alphaSize);
}

/* ---------------------------------------------------------------- corpus */

/* The block of tests/compress/diff.c's decode_case (its header and
   pattern), without the sort: blockSize100k and the nblock bytes. */
static UChar* decode_block ( const uint8_t* data, size_t size, Int32* bs_out, Int32* nb_out )
{
   uint8_t h[8] = { 0 };
   const uint8_t* pat = data + (size < 8 ? size : 8);
   size_t plen = size < 8 ? 0 : size - 8, p = 0;
   Int32 bs, n, nb, k;
   UChar* block;
   memcpy(h, data, size < 8 ? size : 8);
   bs = 1 + (h[0] & 15) % 9;
   n = 100000 * bs;
   nb = 1 + (Int32)((h[1] | h[2] << 8 | (uint32_t)h[3] << 16)
                    % (uint32_t)(h[0] & 128 ? n - 14 : 4096));
   block = malloc(nb);
   for (k = 0; k < nb; ) {
      if (plen == 0) { block[k++] = 0; continue; }
      if (h[0] & 64) {
         Int32 c = 1 + (p + 1 < plen ? pat[p + 1] : 0);
         while (c-- > 0 && k < nb) block[k++] = pat[p];
         p += 2;
      } else
         block[k++] = pat[p++];
      if (p >= plen) p = 0;
   }
   *bs_out = bs; *nb_out = nb;
   return block;
}

static void compress_buf ( UChar* src, unsigned int n, int bs )
{
   unsigned int dlen = n + n / 50 + 1000;
   char* dst = malloc(dlen);
   int r = BZ2_bzBuffToBuffCompress(dst, &dlen, (char*)src, n, bs, 0, 30);
   if (r != BZ_OK) { printf("compress failed: %d\n", r); exit(2); }
   {
      unsigned int olen = n + 16;
      char* out = malloc(olen);
      int dr = BZ2_bzBuffToBuffDecompress(out, &olen, dst, dlen, 0, 0);
      if (dr != BZ_OK || olen != n || (n > 0 && memcmp(out, src, n) != 0)) {
         printf("roundtrip decompress failed: %d\n", dr);
         exit(2);
      }
      free(out);
   }
   free(dst);
}

static UChar* read_file ( const char* name, size_t* size )
{
   FILE* f = fopen(name, "rb");
   UChar* buf;
   long n;
   if (!f) { perror(name); exit(2); }
   fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET);
   buf = malloc(n + 1);
   if (fread(buf, 1, n, f) != (size_t)n) { perror(name); exit(2); }
   fclose(f);
   *size = n;
   return buf;
}

static void run_corpus ( int argc, char** argv )
{
   int a;
   long blocks = 0;
   for (a = 0; a < argc; a++) {
      size_t size;
      Int32 bs, nb;
      UChar* data = read_file(argv[a], &size);
      UChar* block = decode_block(data, size, &bs, &nb);
      compress_buf(block, nb, bs);
      if (size > 0) compress_buf(data, size, 9);
      blocks += 1 + (size > 0);
      free(block); free(data);
   }
   printf("corpus: %d inputs, %ld buffers compressed\n", argc, blocks);
}

static void run_decomp ( int argc, char** argv )
{
   int a;
   unsigned int cap = 2 * 1024 * 1024;
   char* out = malloc(cap);
   for (a = 0; a < argc; a++) {
      size_t size;
      unsigned int olen;
      UChar* data = read_file(argv[a], &size);
      if (size > 5) {
         olen = cap;
         BZ2_bzBuffToBuffDecompress(out, &olen, (char*)(data + 5), (unsigned int)(size - 5),
                                    data[0] & 1, 0);
      }
      olen = cap;
      BZ2_bzBuffToBuffDecompress(out, &olen, (char*)data, (unsigned int)size, 0, 0);
      free(data);
   }
   free(out);
   printf("decomp: %d inputs\n", argc);
}

/* ------------------------------------------------------------- generated */

static uint64_t rng_state;
static uint32_t rnd ( void )
{
   rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
   return (uint32_t)(rng_state >> 16);
}

static const Int32 LIMIT = 0x800000; /* sum of (freq[i] + 2) <= 2^23 */

static Int32 pick_alpha ( void )
{
   static const Int32 edge[] = { 2, 3, 4, 5, 8, 9, 16, 17, 255, 256, 257, 258 };
   switch (rnd() % 3) {
      case 0: return edge[rnd() % (sizeof edge / sizeof edge[0])];
      case 1: return 2 + rnd() % 257;
      default: return 200 + rnd() % 59;
   }
}

static Int32 pick_maxlen ( Int32 alphaSize )
{
   Int32 lo = 1;
   while ((1 << lo) < alphaSize) lo++;
   switch (rnd() % 4) {
      case 0: return 17;
      case 1: return 20;
      case 2: return lo; /* the smallest maxLen with alphaSize <= 2^maxLen */
      default: return lo + rnd() % (21 - lo);
   }
}

/* Fills freq[0 .. alphaSize) with one of several shapes, within LIMIT. */
static int fill_freq ( Int32* freq, Int32 alphaSize )
{
   Int32 i, budget = LIMIT - 2 * alphaSize, shape = rnd() % 10, m;
   double sum = 0;
   for (i = 0; i < 258; i++) freq[i] = (Int32)(0x5a5a5a5a ^ i);
   switch (shape) {
      case 0: /* all zero */
         for (i = 0; i < alphaSize; i++) freq[i] = 0;
         break;
      case 1: /* all equal */
         m = rnd() % (budget / alphaSize + 1);
         for (i = 0; i < alphaSize; i++) freq[i] = m;
         break;
      case 2: { /* Fibonacci: the deepest trees */
         Int32 a = 1 + rnd() % 3, b = 1 + rnd() % 3, t;
         for (i = 0; i < alphaSize; i++) {
            freq[i] = a;
            if (sum + a > budget) { freq[i] = 0; continue; }
            sum += a;
            t = a + b; a = b; b = t;
            if (b > budget) b = budget;
         }
         break;
      }
      case 3: /* powers of two, then zeros */
         for (i = 0; i < alphaSize; i++) {
            freq[i] = (i < 22) ? (1 << i) : 0;
            if (sum + freq[i] > budget) freq[i] = 0;
            sum += freq[i];
         }
         break;
      case 4: /* one huge, the rest 0 or 1 */
         for (i = 0; i < alphaSize; i++) freq[i] = rnd() % 2;
         freq[rnd() % alphaSize] = budget - alphaSize;
         break;
      case 5: /* uniform random, small */
         for (i = 0; i < alphaSize; i++) freq[i] = rnd() % 16;
         break;
      case 6: /* uniform random up to the budget share */
         m = budget / alphaSize;
         for (i = 0; i < alphaSize; i++) freq[i] = rnd() % (m + 1);
         break;
      case 7: { /* exactly at the limit: sum of (freq + 2) == 2^23 */
         Int32 left = budget;
         for (i = 0; i < alphaSize - 1; i++) {
            freq[i] = rnd() % (left / (alphaSize - i) * 2 + 1);
            if (freq[i] > left) freq[i] = left;
            left -= freq[i];
         }
         freq[alphaSize - 1] = left;
         break;
      }
      case 8: /* geometric-ish random: skewed */
         for (i = 0; i < alphaSize; i++) {
            Int32 e = rnd() % 23;
            freq[i] = rnd() % (1 << e);
            if (sum + freq[i] > budget) freq[i] = 0;
            sum += freq[i];
         }
         break;
      default: /* mostly zero, a few random */
         for (i = 0; i < alphaSize; i++)
            freq[i] = (rnd() % 8 == 0) ? (Int32)(rnd() % 100000) : 0;
         for (i = 0, sum = 0; i < alphaSize; i++) {
            if (sum + freq[i] > budget) freq[i] = 0;
            sum += freq[i];
         }
         break;
   }
   return shape;
}

static void run_gen ( long n, uint64_t seed )
{
   long t;
   Int32 freq[258], code[258], limit[258], base[258], perm[258], i;
   UChar len[258];
   rng_state = seed * 2654435761u + 1;
   for (t = 0; t < n; t++) {
      Int32 alphaSize = pick_alpha(), maxLen = pick_maxlen(alphaSize);
      Int32 minLen, maxL;
      fill_freq(freq, alphaSize);
      for (i = 0; i < 258; i++) len[i] = (UChar)(i * 13 + 7);
      for (i = 0; i < 258; i++) {
         code[i] = -100 - i;
         limit[i] = -200 - i;
         base[i] = -300 - i;
         perm[i] = -400 - i;
      }
      BZ2_hbMakeCodeLengths(len, freq, alphaSize, maxLen);
      /* minLen, maxLen as sendMTFValues computes them */
      minLen = 32; maxL = 0;
      for (i = 0; i < alphaSize; i++) {
         if (len[i] > maxL) maxL = len[i];
         if (len[i] < minLen) minLen = len[i];
      }
      BZ2_hbAssignCodes(code, len, minLen, maxL, alphaSize);
      BZ2_hbCreateDecodeTables(limit, base, perm, len, minLen, maxL, alphaSize);
      /* lengths that need not come from a tree (no Kraft inequality) */
      {
         Int32 a = 1 + rnd() % 258, lo = 1 + rnd() % 20, hi = lo + rnd() % (21 - lo);
         for (i = 0; i < 258; i++) len[i] = (UChar)(i < a ? lo + rnd() % (hi - lo + 1) : 99);
         for (i = 0; i < 258; i++) {
            code[i] = -100 - i;
            limit[i] = -200 - i;
            base[i] = -300 - i;
            perm[i] = -400 - i;
         }
         BZ2_hbAssignCodes(code, len, lo, hi, a);
         BZ2_hbCreateDecodeTables(limit, base, perm, len, lo, hi, a);
      }
   }
   printf("gen: %ld cases, seed %llu\n", n, (unsigned long long)seed);
}

static Int32 smallest_maxlen ( Int32 alphaSize )
{
   Int32 lo = 1;
   while ((1 << lo) < alphaSize) lo++;
   return lo;
}

static void fix_case ( Int32* freq, Int32 a )
{
   UChar len[258];
   Int32 code[258], limit[258], base[258], perm[258], i, minLen = 32, maxL = 0;
   for (i = 0; i < 258; i++) len[i] = 0;
   for (i = 0; i < 258; i++) { code[i] = 0; limit[i] = 0; base[i] = 0; perm[i] = 0; }
   BZ2_hbMakeCodeLengths(len, freq, a, smallest_maxlen(a));
   for (i = 0; i < a; i++) {
      if (len[i] > maxL) maxL = len[i];
      if (len[i] < minLen) minLen = len[i];
   }
   BZ2_hbAssignCodes(code, len, minLen, maxL, a);
   BZ2_hbCreateDecodeTables(limit, base, perm, len, minLen, maxL, a);
}

static void run_fix ( long n, uint64_t seed )
{
   Int32 freq[258], a, i;
   long t, cases = 0;
   uint32_t m;
   rng_state = seed * 2654435761u + 1;
   for (i = 0; i < 258; i++) freq[i] = 0;
   for (a = 2; a <= 20; a++)
      for (m = 0; m < (1u << a); m++) {
         for (i = 0; i < a; i++) freq[i] = 1 + ((m >> i) & 1);
         fix_case(freq, a);
         cases++;
      }
   for (a = 21; a <= 258; a++)
      for (t = 0; t < n; t++) {
         uint32_t twos = rnd() % (a + 1);   /* how many weights are 2 */
         for (i = 0; i < a; i++) freq[i] = 1 + (rnd() % (uint32_t)a < twos);
         fix_case(freq, a);
         cases++;
      }
   printf("fix: %ld cases, seed %llu\n", cases, (unsigned long long)seed);
}

int main ( int argc, char** argv )
{
   int i;
   if (argc > 1 && strcmp(argv[1], "-v") == 0) { verbose = 1; argc--; argv++; }
   if (argc >= 2 && strcmp(argv[1], "corpus") == 0)
      run_corpus(argc - 2, argv + 2);
   else if (argc >= 2 && strcmp(argv[1], "decomp") == 0)
      run_decomp(argc - 2, argv + 2);
   else if (argc == 4 && strcmp(argv[1], "gen") == 0)
      run_gen(atol(argv[2]), strtoull(argv[3], 0, 10));
   else if (argc == 4 && strcmp(argv[1], "fix") == 0)
      run_fix(atol(argv[2]), strtoull(argv[3], 0, 10));
   else {
      fprintf(stderr, "usage: diff [-v] corpus|decomp INPUT... | diff [-v] gen|fix N SEED\n");
      return 2;
   }
   printf("make calls %ld, assign calls %ld, decode calls %ld, mismatches %ld, rejected %ld, hangs %ld, "
          "most passes %ld, calls with more than one pass %ld (maxLen 20: %ld)\n",
          n_make, n_assign, n_decode, mismatches, rejected, hangs, passes_max, n_limited,
          n_limited_maxlen20);
   printf("lengths:");
   for (i = 0; i < 256; i++) if (len_hist[i]) printf(" %d:%ld", i, len_hist[i]);
   printf("\n");
   return mismatches || rejected || hangs ? 1 : 0;
}
