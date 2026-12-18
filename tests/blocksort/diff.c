/* Differential test of BZ2_blockSort (fallbackSimpleSort, fvswap,
   fallbackQSort3, fallbackSort, mainGtU, mmed3, mvswap, mainSimpleSort,
   mainQSort3, mainSort, and BZ2_blockSort) in blocksort.c against its Verus
   translation (verus/blocksort, built into a static library).

   blocksort.c is included below with mainSort renamed to C_mainSort and
   BZ2_blockSort renamed to C_BZ2_blockSort; this file defines BZ2_blockSort
   so the real compressor (compress.c, bzlib.c, etc.) calls check_blockSort
   on every block (both nblock < 10000 -> fallbackSort, nblock >= 10000 ->
   mainSort, and abandoned mainSort -> fallbackSort).

   Usage:
     diff corpus INPUT...   for each input: decode_block (tests/compress
                            format), compress & roundtrip decompress, plus
                            direct edge-case tests for both BZ2_blockSort and
                            mainSort.
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define mainSort C_mainSort
#define BZ2_blockSort C_BZ2_blockSort
#include "blocksort.c"
#undef mainSort
#undef BZ2_blockSort

extern int verus_mainSort ( UInt32* ptr,
                            UChar*  block,
                            UInt16* quadrant,
                            UInt32* ftab,
                            Int32   nblock,
                            Int32   verb,
                            Int32*  budget );

extern int verus_blockSort ( EState* s );

static long n_bs_calls = 0, n_bs_small = 0, n_bs_large = 0;
static long n_ms_calls = 0, n_ms_abandoned = 0;
static long mismatches = 0, rejected = 0;

static void check_mainSort ( UInt32* ptr,
                             UChar*  block,
                             UInt16* quadrant,
                             UInt32* ftab,
                             Int32   nblock,
                             Int32   verb,
                             Int32*  budget )
{
   size_t ptr_sz  = (size_t)nblock * sizeof(UInt32);
   size_t blk_sz  = (size_t)(nblock + BZ_N_OVERSHOOT) * sizeof(UChar);
   size_t quad_sz = (size_t)(nblock + BZ_N_OVERSHOOT) * sizeof(UInt16);
   size_t ftab_sz = 65537 * sizeof(UInt32);

   UInt32* ptr_c  = (UInt32*)malloc(ptr_sz);
   UInt32* ptr_v  = (UInt32*)malloc(ptr_sz);
   UChar*  blk_c  = (UChar*)malloc(blk_sz);
   UChar*  blk_v  = (UChar*)malloc(blk_sz);
   UInt16* quad_c = (UInt16*)malloc(quad_sz);
   UInt16* quad_v = (UInt16*)malloc(quad_sz);
   UInt32* ftab_c = (UInt32*)malloc(ftab_sz);
   UInt32* ftab_v = (UInt32*)malloc(ftab_sz);
   Int32   bud_c  = *budget;
   Int32   bud_v  = *budget;
   int     r, bad = 0;

   if (!ptr_c || !ptr_v || !blk_c || !blk_v || !quad_c || !quad_v || !ftab_c || !ftab_v) {
      fprintf(stderr, "oom\n");
      exit(2);
   }

   memset(ptr_c,  0xA5, ptr_sz);  memset(ptr_v,  0xA5, ptr_sz);
   memset(blk_c,  0x5A, blk_sz);  memset(blk_v,  0x5A, blk_sz);
   memset(quad_c, 0x3C, quad_sz); memset(quad_v, 0x3C, quad_sz);
   memset(ftab_c, 0xC3, ftab_sz); memset(ftab_v, 0xC3, ftab_sz);

   memcpy(blk_c, block, (size_t)nblock);
   memcpy(blk_v, block, (size_t)nblock);

   C_mainSort(ptr_c, blk_c, quad_c, ftab_c, nblock, verb, &bud_c);
   r = verus_mainSort(ptr_v, blk_v, quad_v, ftab_v, nblock, verb, &bud_v);

   if (r != 0) { rejected++; bad = 1; }
   if (bud_c != bud_v) bad = 1;
   if (memcmp(ptr_c, ptr_v, ptr_sz) != 0) bad = 1;
   if (memcmp(blk_c, blk_v, blk_sz) != 0) bad = 1;
   if (memcmp(blk_c, block, (size_t)nblock) != 0) bad = 1;
   if (memcmp(quad_c, quad_v, quad_sz) != 0) bad = 1;
   if (memcmp(ftab_c, ftab_v, ftab_sz) != 0) bad = 1;

   if (bad) {
      mismatches++;
      printf("MISMATCH mainSort nblock=%d verb=%d bud_in=%d bud_c=%d bud_v=%d status=%d\n",
             nblock, verb, *budget, bud_c, bud_v, r);
   }

   n_ms_calls++;
   if (bud_c < 0) n_ms_abandoned++;

   memcpy(ptr, ptr_c, ptr_sz);
   memcpy(block, blk_c, blk_sz);
   memcpy(quadrant, quad_c, quad_sz);
   memcpy(ftab, ftab_c, ftab_sz);
   *budget = bud_c;

   free(ptr_c); free(ptr_v);
   free(blk_c); free(blk_v);
   free(quad_c); free(quad_v);
   free(ftab_c); free(ftab_v);
}

static void check_blockSort ( EState* s )
{
   Int32  n       = 100000 * s->blockSize100k;
   Int32  nblock  = s->nblock;
   size_t arr1_sz = (size_t)n * sizeof(UInt32);
   size_t arr2_sz = (size_t)(n + BZ_N_OVERSHOOT) * sizeof(UInt32);
   size_t ftab_sz = 65537 * sizeof(UInt32);

   UInt32* arr1_c = (UInt32*)malloc(arr1_sz);
   UInt32* arr1_v = (UInt32*)malloc(arr1_sz);
   UInt32* arr2_c = (UInt32*)malloc(arr2_sz);
   UInt32* arr2_v = (UInt32*)malloc(arr2_sz);
   UInt32* ftab_c = (UInt32*)malloc(ftab_sz);
   UInt32* ftab_v = (UInt32*)malloc(ftab_sz);
   EState* s_c    = (EState*)malloc(sizeof(EState));
   EState* s_v    = (EState*)malloc(sizeof(EState));
   int     r, bad = 0;

   if (!arr1_c || !arr1_v || !arr2_c || !arr2_v || !ftab_c || !ftab_v || !s_c || !s_v) {
      fprintf(stderr, "oom\n");
      exit(2);
   }

   memset(arr1_c, 0xA5, arr1_sz); memset(arr1_v, 0xA5, arr1_sz);
   memset(arr2_c, 0x5A, arr2_sz); memset(arr2_v, 0x5A, arr2_sz);
   memset(ftab_c, 0xC3, ftab_sz); memset(ftab_v, 0xC3, ftab_sz);

   memcpy(arr2_c, s->block, (size_t)nblock);
   memcpy(arr2_v, s->block, (size_t)nblock);

   memcpy(s_c, s, sizeof(EState));
   memcpy(s_v, s, sizeof(EState));

   s_c->arr1  = arr1_c; s_c->ptr   = arr1_c;
   s_c->arr2  = arr2_c; s_c->block = (UChar*)arr2_c;
   s_c->ftab  = ftab_c;

   s_v->arr1  = arr1_v; s_v->ptr   = arr1_v;
   s_v->arr2  = arr2_v; s_v->block = (UChar*)arr2_v;
   s_v->ftab  = ftab_v;

   C_BZ2_blockSort(s_c);
   r = verus_blockSort(s_v);

   if (r != 0) { rejected++; bad = 1; }
   if (s_c->origPtr != s_v->origPtr) bad = 1;
   if (memcmp(arr1_c, arr1_v, (size_t)nblock * sizeof(UInt32)) != 0) bad = 1;
   if (memcmp(arr2_c, arr2_v, (size_t)nblock) != 0) bad = 1;
   if (memcmp(arr2_c, s->block, (size_t)nblock) != 0) bad = 1;

   if (bad) {
      mismatches++;
      printf("MISMATCH blockSort nblock=%d bs=%d wfact=%d orig_c=%d orig_v=%d status=%d\n",
             nblock, s->blockSize100k, s->workFactor, s_c->origPtr, s_v->origPtr, r);
   }

   n_bs_calls++;
   if (nblock < 10000) n_bs_small++; else n_bs_large++;

   /* Copy results back to caller. */
   memcpy(s->arr1, arr1_c, (size_t)nblock * sizeof(UInt32));
   memcpy(s->arr2, arr2_c, (size_t)nblock);
   s->origPtr = s_c->origPtr;

   free(arr1_c); free(arr1_v);
   free(arr2_c); free(arr2_v);
   free(ftab_c); free(ftab_v);
   free(s_c);    free(s_v);
}

void BZ2_blockSort ( EState* s )
{
   check_blockSort(s);
}

/* ---------------------------------------------------------------- corpus */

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
   block = (UChar*)malloc((size_t)nb);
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

static void compress_buf ( UChar* src, unsigned int n, int bs, int wfact )
{
   unsigned int dlen = n + n / 50 + 1000;
   char* dst = (char*)malloc(dlen);
   int r = BZ2_bzBuffToBuffCompress(dst, &dlen, (char*)src, n, bs, 0, wfact);
   if (r != BZ_OK) { printf("compress failed: %d\n", r); exit(2); }
   {
      unsigned int olen = n + 16;
      char* out = (char*)malloc(olen);
      int dr = BZ2_bzBuffToBuffDecompress(out, &olen, dst, dlen, 0, 0);
      if (dr != BZ_OK || olen != n || (n > 0 && memcmp(out, src, n) != 0)) {
         printf("roundtrip decompress failed: %d\n", dr);
         exit(2);
      }
      free(out);
   }
   free(dst);
}

static void test_direct_mainSort ( const UChar* src, Int32 nblock, Int32 wfact )
{
   UInt32* ptr      = (UInt32*)malloc((size_t)nblock * sizeof(UInt32));
   UChar*  block    = (UChar*)malloc((size_t)(nblock + BZ_N_OVERSHOOT));
   UInt16* quadrant = (UInt16*)malloc((size_t)(nblock + BZ_N_OVERSHOOT) * sizeof(UInt16));
   UInt32* ftab     = (UInt32*)malloc(65537 * sizeof(UInt32));
   Int32   budget   = nblock * ((wfact - 1) / 3);
   memcpy(block, src, (size_t)nblock);
   check_mainSort(ptr, block, quadrant, ftab, nblock, 0, &budget);
   free(ptr); free(block); free(quadrant); free(ftab);
}

static void test_direct_blockSort ( const UChar* src, Int32 nblock, Int32 bs, Int32 wfact )
{
   Int32   n    = 100000 * bs;
   UInt32* arr1 = (UInt32*)malloc((size_t)n * sizeof(UInt32));
   UInt32* arr2 = (UInt32*)malloc((size_t)(n + BZ_N_OVERSHOOT) * sizeof(UInt32));
   UInt32* ftab = (UInt32*)malloc(65537 * sizeof(UInt32));
   EState* s    = (EState*)calloc(1, sizeof(EState));
   if (!arr1 || !arr2 || !ftab || !s) { fprintf(stderr, "oom\n"); exit(2); }
   memcpy(arr2, src, (size_t)nblock);
   s->arr1          = arr1;
   s->ptr           = arr1;
   s->arr2          = arr2;
   s->block         = (UChar*)arr2;
   s->ftab          = ftab;
   s->nblock        = nblock;
   s->blockSize100k = bs;
   s->workFactor    = wfact;
   s->verbosity     = 0;
   check_blockSort(s);
   free(arr1); free(arr2); free(ftab); free(s);
}

static UChar* read_file ( const char* name, size_t* size )
{
   FILE* f = fopen(name, "rb");
   UChar* buf;
   long n;
   if (!f) { perror(name); exit(2); }
   fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET);
   buf = (UChar*)malloc((size_t)n + 1);
   if (fread(buf, 1, (size_t)n, f) != (size_t)n) { perror(name); exit(2); }
   fclose(f);
   *size = (size_t)n;
   return buf;
}

static void run_corpus ( int argc, char** argv )
{
   int a;
   long buffers = 0;
   for (a = 0; a < argc; a++) {
      size_t size;
      Int32 bs, nb;
      UChar* data = read_file(argv[a], &size);
      UChar* block = decode_block(data, size, &bs, &nb);
      compress_buf(block, (unsigned int)nb, bs, 30);
      buffers++;
      if (nb < 10000) {
         Int32 tiled_n = 12000;
         UChar* tiled = (UChar*)malloc((size_t)tiled_n);
         Int32 k;
         for (k = 0; k < tiled_n; k++) tiled[k] = block[k % nb];
         test_direct_mainSort(tiled, tiled_n, 30);
         test_direct_blockSort(tiled, tiled_n, 1, 30);
         free(tiled);
      }
      free(block);
      free(data);
   }
   printf("corpus: %d inputs, %ld buffers compressed\n", argc, buffers);
}

static void run_edges ( void )
{
   Int32 n, k;
   UChar* buf;

   /* 1. Small sizes exercising fallbackSort directly (including % 32 == 0, 1, 31,
         and fallbackSimpleSort / fallbackQSort3 thresholds). */
   {
      static const Int32 small_ns[] = {
         1, 2, 3, 4, 5, 9, 10, 11, 12, 31, 32, 33, 63, 64, 65, 100, 999, 9999
      };
      size_t idx;
      for (idx = 0; idx < sizeof(small_ns) / sizeof(small_ns[0]); idx++) {
         n = small_ns[idx];
         buf = (UChar*)malloc((size_t)n);
         /* all-same */
         memset(buf, 42, (size_t)n);
         test_direct_blockSort(buf, n, 1, 30);
         /* alternating */
         for (k = 0; k < n; k++) buf[k] = (k & 1) ? 0xff : 0x00;
         test_direct_blockSort(buf, n, 1, 30);
         /* pseudo-random */
         for (k = 0; k < n; k++) buf[k] = (UChar)((k * 73 + 19) & 0xff);
         test_direct_blockSort(buf, n, 1, 30);
         free(buf);
      }
   }

   /* 2. All-identical bytes >= 10000: triggers AssertH(1007) rare branch
         in mainSort and fallbackSort if budget < 0. */
   n = 20000;
   buf = (UChar*)malloc((size_t)n);
   memset(buf, 251, (size_t)n);
   test_direct_mainSort(buf, n, 30);
   test_direct_blockSort(buf, n, 1, 1);
   test_direct_blockSort(buf, n, 1, 30);
   free(buf);

   /* 3. Alternating 2-byte pattern: triggers budget < 0 abandonment in mainSort
         followed by fallbackSort inside BZ2_blockSort! */
   n = 50000;
   buf = (UChar*)malloc((size_t)n);
   for (k = 0; k < n; k++) buf[k] = (k & 1) ? 'b' : 'a';
   test_direct_mainSort(buf, n, 1);
   test_direct_mainSort(buf, n, 30);
   test_direct_mainSort(buf, n, 100);
   test_direct_blockSort(buf, n, 1, 1);
   test_direct_blockSort(buf, n, 1, 30);
   test_direct_blockSort(buf, n, 1, 100);
   /* Also test workFactor clamping (< 1 and > 100). */
   test_direct_blockSort(buf, n, 1, 0);
   test_direct_blockSort(buf, n, 1, 200);
   free(buf);

   /* 4. Periodic + rare perturbation: exercises deep qsort + quadrant updates. */
   n = 100000;
   buf = (UChar*)malloc((size_t)n);
   for (k = 0; k < n; k++) buf[k] = (UChar)((k % 17) + 'A');
   buf[n - 1] = 0;
   buf[n / 2] = 255;
   test_direct_mainSort(buf, n, 30);
   test_direct_blockSort(buf, n, 2, 30);
   free(buf);

   /* 5. Boundary sizes: nblock == 10000 (minimum mainSort) and nblock == 10001. */
   for (n = 10000; n <= 10001; n++) {
      buf = (UChar*)malloc((size_t)n);
      for (k = 0; k < n; k++) buf[k] = (UChar)((k * 37 + 13) & 0xff);
      test_direct_mainSort(buf, n, 30);
      test_direct_blockSort(buf, n, 1, 30);
      free(buf);
   }

   /* 6. Rejected preconditions check for verus_mainSort and verus_blockSort. */
   {
      Int32 bud = 0;
      EState bad_s;
      memset(&bad_s, 0, sizeof(bad_s));
      if (verus_mainSort(NULL, NULL, NULL, NULL, 9999, 0, &bud) != -1) mismatches++;
      if (verus_mainSort(NULL, NULL, NULL, NULL, 899987, 0, &bud) != -1) mismatches++;
      bud = -1;
      if (verus_mainSort(NULL, NULL, NULL, NULL, 10000, 0, &bud) != -1) mismatches++;
      if (verus_mainSort(NULL, NULL, NULL, NULL, 10000, 0, NULL) != -1) mismatches++;

      if (verus_blockSort(NULL) != -1) mismatches++;
      bad_s.blockSize100k = 0; bad_s.nblock = 1;
      if (verus_blockSort(&bad_s) != -1) mismatches++;
      bad_s.blockSize100k = 10; bad_s.nblock = 1;
      if (verus_blockSort(&bad_s) != -1) mismatches++;
      bad_s.blockSize100k = 1; bad_s.nblock = 0;
      if (verus_blockSort(&bad_s) != -1) mismatches++;
      bad_s.blockSize100k = 1; bad_s.nblock = 100000 - 13;
      if (verus_blockSort(&bad_s) != -1) mismatches++;
   }

   printf("edges: done\n");
}

int main ( int argc, char** argv )
{
   if (argc < 2) {
      fprintf(stderr, "usage: diff corpus INPUT...\n");
      return 2;
   }
   if (strcmp(argv[1], "corpus") == 0) {
      run_corpus(argc - 2, argv + 2);
      run_edges();
   } else {
      fprintf(stderr, "unknown mode: %s\n", argv[1]);
      return 2;
   }
   printf("total: %ld blockSort calls (%ld small/fallback, %ld >=10000), %ld mainSort calls (%ld abandoned), %ld mismatches, %ld rejected\n",
          n_bs_calls, n_bs_small, n_bs_large, n_ms_calls, n_ms_abandoned, mismatches, rejected);
   return mismatches != 0 ? 1 : 0;
}
