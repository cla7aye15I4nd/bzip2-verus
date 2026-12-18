/* Differential test of BZ2_decompress: the same program is linked once with
   the C decompress.c and once with the Verus translation (libverus_decompress.a), and
   the two outputs are compared byte for byte (cargo lab diff decompress).

   Input format (as bzip2-lean/lean/Tests/decompress_fuzz.c):
     byte 0     bit 0: small; bits 1-7, mod 3: chunking: 0 random chunk
                sizes, 1 one byte per call, 2 one call for it all
     bytes 1-4  the seed of the random chunk sizes
     the rest   the stream
   Each input runs in several variants: small 0 and 1, each chunking (the
   random one with two seeds), and with an allocator that fails at its 2nd
   or 3rd call. Each variant runs twice:
   - "direct": BZ2_decompress on the DState of BZ2_bzDecompressInit, as
     decompress_replay.c does: the DState after every call ("C" lines) and
     hashes of its arrays ("H" lines; after an error, a decoded block, every
     16th call and the last);
   - "library": BZ2_bzDecompress (bzlib.c) on the same chunks with random
     output buffer sizes: the return codes and a hash of the output.
   Usage: difftest INPUT... */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bzlib_private.h"

typedef struct {
   int small, mode;
   uint32_t seed;
   const char* buf;
   unsigned long len;
} Input;

static Input parse_input ( const uint8_t* data, size_t size )
{
   uint8_t h[5] = { 0 };
   Input in;
   memcpy(h, data, size < 5 ? size : 5);
   in.small = h[0] & 1;
   in.mode = (h[0] >> 1) % 3;
   in.seed = h[1] | h[2] << 8 | h[3] << 16 | (uint32_t)h[4] << 24;
   in.buf = (const char*)data + (size < 5 ? size : 5);
   in.len = size < 5 ? 0 : size - 5;
   return in;
}

static uint32_t rng_x;
static uint32_t rng_next ( void )
{
   rng_x ^= rng_x << 13; rng_x ^= rng_x >> 17; rng_x ^= rng_x << 5;
   return rng_x;
}

static unsigned long chunk_size ( int mode, unsigned long rest )
{
   uint32_t k, y;
   unsigned long n;
   if (mode == 1) return 1;
   if (mode == 2) return rest;
   k = rng_next() % 8; y = rng_next();
   n = k < 2 ? 1 : k == 2 ? 1 + y % 4 : k < 6 ? 1 + y % 256
       : k == 6 ? 1 + y % 65536 : rest;
   return n < rest ? n : rest;
}

/* calloc, as the Lean harness: the C reads ll4 bytes before writing them
   (NOTES.md, finding F1), which the translation zero-fills. */
static long n_alloc, fail_at;
static void* zalloc ( void* o, int n, int m )
{
   (void)o;
   n_alloc++;
   if (fail_at != 0 && n_alloc == fail_at) return NULL;
   return calloc(n, m);
}
static void zfree ( void* o, void* p ) { (void)o; free(p); }

#define FNV0 0xcbf29ce484222325ULL
#define FNVP 0x100000001b3ULL
static uint64_t mix(uint64_t h, int64_t v) { return (h ^ (uint64_t)v) * FNVP; }
static uint64_t h_i32(const Int32 *a, long n) { uint64_t h = FNV0; long i; for (i = 0; i < n; i++) h = mix(h, a[i]); return h; }
static uint64_t h_u32(const UInt32 *a, long n) { uint64_t h = FNV0; long i; for (i = 0; i < n; i++) h = mix(h, (int64_t)a[i]); return h; }
static uint64_t h_u16(const UInt16 *a, long n) { uint64_t h = FNV0; long i; for (i = 0; i < n; i++) h = mix(h, a[i]); return h; }
static uint64_t h_u8(const UChar *a, long n) { uint64_t h = FNV0; long i; for (i = 0; i < n; i++) h = mix(h, a[i]); return h; }

static long row(Int32 *p, Int32 (*arr)[BZ_MAX_ALPHA_SIZE]) {
   if (p == NULL) return -1;
   return (long)(p - &arr[0][0]) / BZ_MAX_ALPHA_SIZE;
}

/* The DState is calloc'ed: a field the C has not written yet is 0 in both. */
static void dump_line(unsigned long n, int r, DState *s, const char *buf) {
   bz_stream *strm = s->strm;
   printf("C %lu %d %d %u %d %ld %u %u %u %u %u %d %u %d %d | ",
          n, r, s->state, s->bsBuff, s->bsLive, (long)(strm->next_in - buf), strm->avail_in,
          strm->total_in_lo32, strm->total_in_hi32, s->currBlockNo, (unsigned)s->smallDecompress,
          s->blockSize100k,
          s->tt != NULL, s->ll16 != NULL, s->ll4 != NULL);
   printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %ld %ld %ld\n",
          s->save_i, s->save_j, s->save_t, s->save_alphaSize, s->save_nGroups, s->save_nSelectors,
          s->save_EOB, s->save_groupNo, s->save_groupPos, s->save_nextSym, s->save_nblockMAX,
          s->save_nblock, s->save_es, s->save_N, s->save_curr, s->save_zt, s->save_zn, s->save_zvec,
          s->save_zj, s->save_gSel, s->save_gMinlen, row(s->save_gLimit, s->limit),
          row(s->save_gBase, s->base), row(s->save_gPerm, s->perm));
}

static void dump_out(DState *s) {
   printf("O %d %u %d %u %d %u %u %u %d %d\n", s->origPtr, s->tPos, s->k0, s->storedBlockCRC,
          s->nblock_used, (unsigned)s->blockRandomised, (unsigned)s->state_out_ch,
          s->calculatedBlockCRC, s->rNToGo, s->rTPos);
}

static void dump_hash(DState *s) {
   long n = s->blockSize100k >= 1 && s->blockSize100k <= 9 ? (long)s->blockSize100k * 100000 : 0;
   printf("H %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %d %u\n",
          (unsigned long long)h_i32(s->unzftab, 256), (unsigned long long)h_i32(s->cftab, 257),
          (unsigned long long)h_i32(s->cftabCopy, 257), (unsigned long long)h_u8(s->inUse, 256),
          (unsigned long long)h_u8(s->inUse16, 16), (unsigned long long)h_u8(s->seqToUnseq, 256),
          (unsigned long long)h_u8(s->mtfa, MTFA_SIZE), (unsigned long long)h_i32(s->mtfbase, 16),
          (unsigned long long)h_u8(s->selector, BZ_MAX_SELECTORS),
          (unsigned long long)h_u8(s->selectorMtf, BZ_MAX_SELECTORS),
          (unsigned long long)h_u8(&s->len[0][0], 6 * 258), (unsigned long long)h_i32(&s->limit[0][0], 6 * 258),
          (unsigned long long)h_i32(&s->base[0][0], 6 * 258), (unsigned long long)h_i32(&s->perm[0][0], 6 * 258),
          (unsigned long long)h_i32(s->minLens, 6),
          (unsigned long long)(s->tt && n ? h_u32(s->tt, n) : FNV0),
          (unsigned long long)(s->ll16 && n ? h_u16(s->ll16, n) : FNV0),
          (unsigned long long)(s->ll4 && n ? h_u8(s->ll4, (1 + n) >> 1) : FNV0),
          s->nInUse, s->storedCombinedCRC);
}

static void run_direct ( Input in )
{
   unsigned long pos = 0, n = 0;
   bz_stream strm;
   DState* s;
   int r = 0;
   memset(&strm, 0, sizeof strm);
   strm.bzalloc = zalloc; strm.bzfree = zfree;
   n_alloc = 0;
   if (BZ2_bzDecompressInit(&strm, 0, in.small) != BZ_OK) { printf("I init failed\n"); return; }
   s = strm.state;
   strm.next_in = (char*)in.buf;
   rng_x = in.seed == 0 ? 1 : in.seed;
   for (;;) {
      if (strm.avail_in == 0 && pos < in.len) {
         unsigned long sz = chunk_size(in.mode, in.len - pos);
         strm.next_in = (char*)in.buf + pos; strm.avail_in = sz; pos += sz;
      } else if (strm.avail_in == 0 && n > 0)
         break;
      r = BZ2_decompress(s);
      n++;
      dump_line(n, r, s, in.buf);
      if (s->state == BZ_X_OUTPUT && r == BZ_OK) dump_out(s);
      if (r != BZ_OK || s->state == BZ_X_OUTPUT || n % 16 == 0) dump_hash(s);
      if (r != BZ_OK) break;
      if (s->state == BZ_X_OUTPUT) s->state = BZ_X_BLKHDR_1;
   }
   dump_hash(s);
   BZ2_bzDecompressEnd(&strm);
}

static void run_library ( Input in )
{
   static char out[65536];
   unsigned long pos = 0, calls = 0;
   uint64_t h = FNV0;
   unsigned long long total = 0;
   bz_stream strm;
   int r;
   memset(&strm, 0, sizeof strm);
   strm.bzalloc = zalloc; strm.bzfree = zfree;
   n_alloc = 0;
   if (BZ2_bzDecompressInit(&strm, 0, in.small) != BZ_OK) { printf("L init failed\n"); return; }
   strm.next_in = (char*)in.buf;
   rng_x = in.seed == 0 ? 7 : in.seed ^ 0x5bd1e995;
   for (;;) {
      unsigned int osz = 1 + rng_next() % (rng_next() % 2 ? 16 : 65536);
      unsigned long i;
      if (strm.avail_in == 0 && pos < in.len) {
         unsigned long sz = chunk_size(in.mode, in.len - pos);
         strm.next_in = (char*)in.buf + pos; strm.avail_in = sz; pos += sz;
      }
      strm.next_out = out; strm.avail_out = osz;
      r = BZ2_bzDecompress(&strm);
      calls++;
      for (i = 0; i < osz - strm.avail_out; i++) h = mix(h, (unsigned char)out[i]);
      total += osz - strm.avail_out;
      if (r != BZ_OK) break;
      if (strm.avail_in == 0 && pos >= in.len && strm.avail_out != 0) break;
      if (calls > 50000000) break;
   }
   printf("L %d %lu %llu %llu %u %u\n", r, calls, total, (unsigned long long)h,
          strm.total_in_lo32, strm.total_out_lo32);
   BZ2_bzDecompressEnd(&strm);
}

int main ( int argc, char **argv )
{
   int a, v;
   for (a = 1; a < argc; a++) {
      FILE *f = fopen(argv[a], "rb");
      long size;
      uint8_t *data;
      Input in0;
      if (!f) { perror(argv[a]); return 2; }
      fseek(f, 0, SEEK_END); size = ftell(f); fseek(f, 0, SEEK_SET);
      data = malloc(size + 1);
      if (fread(data, 1, size, f) != (size_t)size) { perror(argv[a]); return 2; }
      fclose(f);
      in0 = parse_input(data, size);
      /* variants: 0-7 small x {random seed, random other seed, bytewise,
         whole}; 8-11 whole, small 0/1, allocator failing at call 2/3 */
      for (v = 0; v < 12; v++) {
         Input in = in0;
         fail_at = 0;
         if (v < 8) {
            in.small = v & 1;
            in.mode = (v >> 1) < 2 ? 0 : (v >> 1) == 2 ? 1 : 2;
            if ((v >> 1) == 1) in.seed ^= 0x9e3779b9u;
         } else {
            in.small = v & 1;
            in.mode = 2;
            fail_at = v < 10 ? 2 : 3;
         }
         printf("CASE %s %d %u %d %d %ld\n", argv[a], v, in.seed, in.small, in.mode, fail_at);
         run_direct(in);
         run_library(in);
      }
      free(data);
   }
   return 0;
}
