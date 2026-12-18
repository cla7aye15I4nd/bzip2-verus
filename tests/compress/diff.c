/* Differential test of generateMTFValues (compress.c) against its Verus
   translation (verus/compress, built into a static library).

   Each input of tests/corpus/c decodes into the state in which
   BZ2_compressBlock calls generateMTFValues, in the allocations of
   BZ2_bzCompressInit (decode_case: the input format of the Lean pilot's
   compress_fuzz.c, copied below). The state is copied, allocations and all;
   the real C function runs on one copy and verus_generateMTFValues on the
   other. Then the whole EState (pointer fields aside), all of arr1 and all of
   arr2 must be equal byte for byte, and the Verus entry must return 0.

   Usage: diff [-v] INPUT...   (-v prints nInUse, nMTF, mtfFreq, unseqToSeq
   and mtfv of each case, in the text of the Lean pilot's compress_replay.c) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "compress.c"

extern int verus_generateMTFValues ( EState* s );

static uint32_t xorshift ( uint32_t* x )
{
   *x ^= *x << 13; *x ^= *x >> 17; *x ^= *x << 5;
   return *x;
}

/* From bzip2-lean lean/Tests/compress_fuzz.c: decodes an input into a fresh
   EState; free it with free_case.
     byte 0     bits 0-3: blockSize100k = 1 + bits % 9;
                bits 4-5: ptr is 0 the output of BZ2_blockSort, 1 the
                identity, 2 or 3 a random permutation;
                bit 6: the pattern is run-length coded;
                bit 7: a large block, else nblock is at most 4096
     bytes 1-3  nblock = 1 + u24 % m, m = n - 14 for a large block, else 4096
     bytes 4-7  the seed of the random permutation
     the rest   the pattern, repeated to fill the block */
static EState* decode_case ( const uint8_t* data, size_t size )
{
   uint8_t h[8] = { 0 };
   const uint8_t* pat = data + (size < 8 ? size : 8);
   size_t plen = size < 8 ? 0 : size - 8, p = 0;
   Int32 bs, n, nb, k, mode;
   uint32_t rng;
   EState* s = calloc(1, sizeof(EState));
   memcpy(h, data, size < 8 ? size : 8);
   bs = 1 + (h[0] & 15) % 9;
   mode = (h[0] >> 4) & 3;
   n = 100000 * bs;
   nb = 1 + (Int32)((h[1] | h[2] << 8 | (uint32_t)h[3] << 16)
                    % (uint32_t)(h[0] & 128 ? n - 14 : 4096));
   rng = h[4] | h[5] << 8 | h[6] << 16 | (uint32_t)h[7] << 24;
   if (rng == 0) rng = 1;

   s->arr1 = calloc(n, sizeof(UInt32));
   s->arr2 = calloc(n + BZ_N_OVERSHOOT, sizeof(UInt32));
   s->ftab = calloc(65537, sizeof(UInt32));
   s->ptr = (UInt32*)s->arr1;
   s->mtfv = (UInt16*)s->arr1;
   s->block = (UChar*)s->arr2;
   s->blockSize100k = bs;
   s->workFactor = 30;
   s->nblock = nb;

   for (k = 0; k < nb; ) {
      if (plen == 0) { s->block[k++] = 0; continue; }
      if (h[0] & 64) {
         Int32 c = 1 + (p + 1 < plen ? pat[p + 1] : 0);
         while (c-- > 0 && k < nb) s->block[k++] = pat[p];
         p += 2;
      } else
         s->block[k++] = pat[p++];
      if (p >= plen) p = 0;
   }
   for (k = 0; k < nb; k++) s->inUse[s->block[k]] = True;

   if (mode == 0)
      BZ2_blockSort(s);
   else {
      for (k = 0; k < nb; k++) s->ptr[k] = k;
      if (mode >= 2)
         for (k = nb - 1; k > 0; k--) {
            Int32 j = xorshift(&rng) % (uint32_t)(k + 1);
            UInt32 t = s->ptr[k]; s->ptr[k] = s->ptr[j]; s->ptr[j] = t;
         }
   }

   /* Recognizable values in the fields the function writes. */
   s->nInUse = 12345;
   s->nMTF = -7;
   for (k = 0; k < 256; k++) s->unseqToSeq[k] = (UChar)((k * 7 + 3) % 256);
   for (k = 0; k < 258; k++) s->mtfFreq[k] = -1000 - k;
   return s;
}

static void free_case ( EState* s )
{
   free(s->arr1); free(s->arr2); free(s->ftab); free(s);
}

static size_t arr1_bytes ( EState* s )
{
   return (size_t)100000 * s->blockSize100k * sizeof(UInt32);
}

static size_t arr2_bytes ( EState* s )
{
   return ((size_t)100000 * s->blockSize100k + BZ_N_OVERSHOOT) * sizeof(UInt32);
}

/* A copy of s in fresh allocations, with the aliases of BZ2_bzCompressInit. */
static EState* copy_case ( EState* s )
{
   EState* t = malloc(sizeof(EState));
   memcpy(t, s, sizeof(EState));
   t->arr1 = malloc(arr1_bytes(s));
   t->arr2 = malloc(arr2_bytes(s));
   t->ftab = malloc(65537 * sizeof(UInt32));
   memcpy(t->arr1, s->arr1, arr1_bytes(s));
   memcpy(t->arr2, s->arr2, arr2_bytes(s));
   memcpy(t->ftab, s->ftab, 65537 * sizeof(UInt32));
   t->ptr = (UInt32*)t->arr1;
   t->mtfv = (UInt16*)t->arr1;
   t->block = (UChar*)t->arr2;
   return t;
}

/* 0 if the two states are equal, pointer fields aside. */
static int compare ( EState* c, EState* v )
{
   EState a, b;
   memcpy(&a, c, sizeof(EState));
   memcpy(&b, v, sizeof(EState));
   b.arr1 = a.arr1; b.arr2 = a.arr2; b.ftab = a.ftab;
   b.ptr = a.ptr; b.block = a.block; b.mtfv = a.mtfv;
   if (memcmp(&a, &b, sizeof(EState)) != 0) return 1;
   if (memcmp(c->arr1, v->arr1, arr1_bytes(c)) != 0) return 2;
   if (memcmp(c->arr2, v->arr2, arr2_bytes(c)) != 0) return 3;
   if (memcmp(c->ftab, v->ftab, 65537 * sizeof(UInt32)) != 0) return 4;
   return 0;
}

int main ( int argc, char** argv )
{
   int a, first = 1, verbose = 0;
   long cases = 0, mismatches = 0, symbols = 0, maxblock = 0;
   if (sizeof(EState) != 55776) {
      fprintf(stderr, "sizeof(EState) = %lu, the Verus struct has 55776\n",
              (unsigned long)sizeof(EState));
      return 2;
   }
   if (argc > 1 && strcmp(argv[1], "-v") == 0) { verbose = 1; first = 2; }
   for (a = first; a < argc; a++) {
      FILE* f = fopen(argv[a], "rb");
      long size;
      uint8_t* data;
      EState *s, *t;
      int rv, d;
      Int32 k;
      if (!f) { perror(argv[a]); return 2; }
      fseek(f, 0, SEEK_END); size = ftell(f); fseek(f, 0, SEEK_SET);
      data = malloc(size > 0 ? size : 1);
      if (fread(data, 1, size, f) != (size_t)size) { perror(argv[a]); return 2; }
      fclose(f);
      s = decode_case(data, size);
      t = copy_case(s);
      generateMTFValues(s);
      rv = verus_generateMTFValues(t);
      d = rv != 0 ? 5 : compare(s, t);
      cases++;
      symbols += s->nMTF;
      if (s->nblock > maxblock) maxblock = s->nblock;
      if (d != 0) {
         mismatches++;
         printf("MISMATCH %s: %s\n", argv[a],
                d == 1 ? "EState" : d == 2 ? "arr1" : d == 3 ? "arr2" :
                d == 4 ? "ftab" : "verus_generateMTFValues returned nonzero");
      }
      if (verbose) {
         printf("case %d nInUse %d nMTF %d\nfreq", a - first, s->nInUse, s->nMTF);
         for (k = 0; k < 258; k++) printf(" %d", s->mtfFreq[k]);
         printf("\nuseq");
         for (k = 0; k < 256; k++) printf(" %u", s->unseqToSeq[k]);
         printf("\nmtfv");
         for (k = 0; k < s->nMTF; k++) printf(" %u", s->mtfv[k]);
         printf("\n");
      }
      free_case(s);
      free_case(t);
      free(data);
   }
   printf("cases %ld, MTF symbols %ld, largest nblock %ld, mismatches %ld\n",
          cases, symbols, maxblock, mismatches);
   return mismatches != 0;
}
