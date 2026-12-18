/* huffman.c with its functions renamed K_* and an AssertH that counts the
   passes of the outer loop of BZ2_hbMakeCodeLengths (AssertH 2001 runs once
   per pass) and stops a call after 1000 passes. The code of the functions
   is huffman.c's, unchanged. */
#include <setjmp.h>
#include "bzlib_private.h"

long huff_passes;
jmp_buf huff_stop;

#undef AssertH
#define AssertH(cond,errcode)                                           \
   { if ((errcode) == 2001 && ++huff_passes > 1000) longjmp(huff_stop, 1); \
     if (!(cond)) BZ2_bz__AssertH__fail ( errcode ); }

#define BZ2_hbMakeCodeLengths K_hbMakeCodeLengths
#define BZ2_hbAssignCodes K_hbAssignCodes
#define BZ2_hbCreateDecodeTables K_hbCreateDecodeTables
#include "huffman.c"
