// Verified high-level FILE* API of bzip2 (bzlib.c lines 885-1380):
//   myfeof, BZ2_bzWriteOpen, BZ2_bzWrite, BZ2_bzWriteClose64,
//   BZ2_bzReadOpen, BZ2_bzReadClose, BZ2_bzRead, BZ2_bzReadGetUnused,
//   BZ2_bzlibVersion.
// Verified with `--no-cheating`: 0 external_body, 0 assume, 0 admit.
use core::ffi::c_void;
use libc_io::{c_ferror, c_fflush, c_fgetc, c_fread, c_fwrite, c_ungetc, CFile, FilePerm};
use libc_spec::{c_free, c_malloc, malloc_block};
use bzlib_sys::{AllocFn, BzStream, FreeFn};
use verus_bzlib_comp::spec::{
    comp_inv, in_ok as comp_in_ok, out_buf_ok as comp_out_ok, CompPerm,
};
use verus_bzlib_comp::stream::{BZ2_bzCompress, BZ2_bzCompressEnd, BZ2_bzCompressInit};
use verus_bzlib_decomp::bzlib::{
    decomp_inv, decomp_state_ok, out_ok as decomp_out_ok, out_written, BZ2_bzDecompress,
    BZ2_bzDecompressEnd, BZ2_bzDecompressInit, DecompPerm,
};
use verus_common::arr::{carve, elem, rd, uncarve, wr, Arr};
use verus_common::estate::{bz_stream, ini, val, EState};
use verus_decompress::decompress::in_ok as decomp_in_ok;
use vstd::layout::{align_of, size_of};
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
    vstd::layout::align_of_u8,
};

// ---------------------------------------------------------------------------
// Constants from bzlib.h / bzlib_private.h
// ---------------------------------------------------------------------------

pub const BZ_RUN: i32 = 0;
pub const BZ_FLUSH: i32 = 1;
pub const BZ_FINISH: i32 = 2;

pub const BZ_OK: i32 = 0;
pub const BZ_RUN_OK: i32 = 1;
pub const BZ_FLUSH_OK: i32 = 2;
pub const BZ_FINISH_OK: i32 = 3;
pub const BZ_STREAM_END: i32 = 4;

pub const BZ_SEQUENCE_ERROR: i32 = -1;
pub const BZ_PARAM_ERROR: i32 = -2;
pub const BZ_MEM_ERROR: i32 = -3;
pub const BZ_DATA_ERROR: i32 = -4;
pub const BZ_DATA_ERROR_MAGIC: i32 = -5;
pub const BZ_IO_ERROR: i32 = -6;
pub const BZ_UNEXPECTED_EOF: i32 = -7;
pub const BZ_OUTBUFF_FULL: i32 = -8;
pub const BZ_CONFIG_ERROR: i32 = -9;

pub const BZ_MAX_UNUSED: i32 = 5000;
pub const BZ_FALSE: u8 = 0;
pub const BZ_TRUE: u8 = 1;
pub const C_EOF: i32 = -1;

// ---------------------------------------------------------------------------
// Internal bzFile representation (opaque BZFILE* in C)
// ---------------------------------------------------------------------------
// Allocated as a single 5104-byte malloc block split into 3 disjoint regions:
//   [base + 0,   base + 24)   : PointsTo<BzFileMeta> (size 24, align 8)
//   [base + 24,  base + 104)  : PointsTo<BzStream>   (size 80, align 8)
//   [base + 104, base + 5104) : Arr<u8>              (n = 5000, align 1)

pub const BZFILE_META_SIZE: usize = 24;
pub const BZFILE_STRM_OFF: usize = 24;
pub const BZFILE_STRM_SIZE: usize = 80;
pub const BZFILE_BUF_OFF: usize = 104;
pub const BZFILE_TOTAL_SIZE: usize = 5104;

#[repr(C)]
pub struct BzFileMeta {
    pub handle: *mut CFile,
    pub bufN: i32,
    pub writing: u8,
    pub _pad0: [u8; 3],
    pub lastErr: i32,
    pub initialisedOk: u8,
    pub _pad1: [u8; 3],
}

pub open spec fn bzfile_layouts_ok() -> bool {
    &&& size_of::<BzFileMeta>() == 24
    &&& align_of::<BzFileMeta>() == 8
    &&& size_of::<BzStream>() == 80
    &&& align_of::<BzStream>() == 8
}

/// Tracked ownership of an open `BZFILE*` handle (excludes `FilePerm`, which
/// remains owned by the caller because `BZ2_bzWriteOpen`/`BZ2_bzReadOpen`
/// borrow the `FILE*` and never close it).
pub tracked struct BzFilePerm {
    pub tracked meta: PointsTo<BzFileMeta>,
    pub tracked strm: Option<PointsTo<BzStream>>,
    pub tracked buf: Option<Arr<u8>>,
    pub tracked comp: Option<CompPerm>,
    pub tracked decomp: Option<DecompPerm>,
    pub ghost base: *mut u8,
}

pub open spec fn bzfile_meta_ptr(base: *mut u8) -> *mut BzFileMeta {
    base as *mut BzFileMeta
}

pub open spec fn bzfile_strm_ptr(base: *mut u8) -> *mut BzStream {
    base.with_addr((base.addr() + BZFILE_STRM_OFF) as usize) as *mut BzStream
}

pub open spec fn bzfile_buf_ptr(base: *mut u8) -> *mut u8 {
    base.with_addr((base.addr() + BZFILE_BUF_OFF) as usize)
}

/// Full structural invariant of an open `BZFILE*` handle between API calls.
pub open spec fn bzfile_inv(base: *mut u8, p: BzFilePerm) -> bool {
    &&& bzfile_layouts_ok()
    &&& malloc_block(base, BZFILE_TOTAL_SIZE as int)
    &&& base.addr() != 0
    &&& base.addr() as int % 8 == 0
    &&& base.addr() + BZFILE_TOTAL_SIZE < usize::MAX
    &&& base@.metadata == ()
    &&& p.base == base
    &&& p.meta.ptr() == bzfile_meta_ptr(base)
    &&& p.meta.is_init()
    &&& p.strm.is_some()
    &&& p.strm.unwrap().ptr() == bzfile_strm_ptr(base)
    &&& p.strm.unwrap().is_init()
    &&& p.buf.is_some()
    &&& p.buf.unwrap().wf()
    &&& p.buf.unwrap().base == bzfile_buf_ptr(base)
    &&& p.buf.unwrap().n == BZ_MAX_UNUSED as nat
    &&& p.meta.value().handle.addr() != 0
    &&& p.meta.value().initialisedOk == BZ_TRUE
    &&& p.meta.value().writing != 0 ==> {
        &&& p.comp.is_some()
        &&& comp_inv(bzfile_strm_ptr(base), p.comp.unwrap())
        &&& p.strm.unwrap().value().state == p.comp.unwrap().sp.ptr() as *mut c_void
        &&& p.decomp.is_none()
        &&& p.meta.value().lastErr != BZ_STREAM_END
        &&& p.meta.value().lastErr == BZ_OK ==> p.strm.unwrap().value().avail_in == 0
        &&& p.strm.unwrap().value().avail_in <= i32::MAX as u32
    }
    &&& p.meta.value().writing == 0 ==> {
        &&& p.decomp.is_some()
        &&& decomp_state_ok(bzfile_strm_ptr(base), p.strm.unwrap(), p.decomp.unwrap())
        &&& (p.meta.value().lastErr == BZ_OK || p.meta.value().lastErr == BZ_STREAM_END)
            ==> decomp_inv(bzfile_strm_ptr(base), p.strm.unwrap(), p.decomp.unwrap())
        &&& p.comp.is_none()
        &&& 0 <= p.meta.value().bufN <= BZ_MAX_UNUSED
        &&& p.strm.unwrap().value().avail_in <= p.meta.value().bufN as u32
        &&& (p.strm.unwrap().value().next_in as *mut u8) == elem(
            p.buf.unwrap().base,
            p.meta.value().bufN as int - p.strm.unwrap().value().avail_in as int,
        )
        &&& forall|k: int| 0 <= k < p.meta.value().bufN ==> (#[trigger] p.buf.unwrap().m[k]).is_init()
    }
}

// ---------------------------------------------------------------------------
// Proof helpers for splitting/rejoining Arr<u8> slices
// ---------------------------------------------------------------------------

proof fn split_arr_mut(tracked a: &mut Arr<u8>, k: nat) -> (tracked hi: Arr<u8>)
    requires
        old(a).wf(),
        k <= old(a).n,
    ensures
        final(a).wf(),
        final(a).base == old(a).base,
        final(a).n == k,
        forall|i: int| 0 <= i < k ==> (#[trigger] final(a).m[i]) == old(a).m[i],
        hi.wf(),
        hi.base == elem(old(a).base, k as int),
        hi.n == (old(a).n - k) as nat,
        forall|i: int| 0 <= i < old(a).n - k ==> (#[trigger] hi.m[i]) == old(a).m[i + k],
    decreases old(a).n - k,
{
    if k == a.n {
        Arr::<u8> {
            m: Map::tracked_empty(),
            base: elem(a.base, k as int),
            n: 0nat,
        }
    } else {
        let last: int = a.n as int - 1;
        let tracked pt = a.m.tracked_remove(last);
        a.n = (a.n - 1) as nat;
        let tracked mut hi = split_arr_mut(a, k);
        hi.m.tracked_insert(last - k as int, pt);
        hi.n = (hi.n + 1) as nat;
        assert(hi.wf()) by {
            assert(elem(hi.base, last - k as int) == elem(old(a).base, last));
        };
        hi
    }
}

proof fn join_arr_mut(tracked lo: &mut Arr<u8>, tracked hi: Arr<u8>)
    requires
        old(lo).wf(),
        hi.wf(),
        hi.base == elem(old(lo).base, old(lo).n as int),
        old(lo).base.addr() + (old(lo).n + hi.n) <= usize::MAX + 1,
    ensures
        final(lo).wf(),
        final(lo).base == old(lo).base,
        final(lo).n == old(lo).n + hi.n,
        forall|i: int| 0 <= i < old(lo).n ==> (#[trigger] final(lo).m[i]) == old(lo).m[i],
        forall|i: int| 0 <= i < hi.n ==> (#[trigger] final(lo).m[i + old(lo).n]) == hi.m[i],
    decreases hi.n,
{
    if hi.n == 0 {
    } else {
        let tracked mut hm = hi.m;
        let last: int = hi.n as int - 1;
        let tracked pt = hm.tracked_remove(last);
        let tracked hi_prev = Arr::<u8> { m: hm, base: hi.base, n: (hi.n - 1) as nat };
        let ghost orig_lo_n = lo.n;
        join_arr_mut(lo, hi_prev);
        lo.m.tracked_insert((orig_lo_n as int) + last, pt);
        lo.n = orig_lo_n + hi.n;
        assert(lo.wf()) by {
            assert(elem(lo.base, (orig_lo_n as int) + last) == elem(hi.base, last));
        };
    }
}

pub proof fn split_arr(tracked a: Arr<u8>, k: nat) -> (tracked r: (Arr<u8>, Arr<u8>))
    requires
        a.wf(),
        k <= a.n,
    ensures
        r.0.wf(),
        r.0.base == a.base,
        r.0.n == k,
        forall|i: int| 0 <= i < k ==> (#[trigger] r.0.m[i]) == a.m[i],
        r.1.wf(),
        r.1.base == elem(a.base, k as int),
        r.1.n == (a.n - k) as nat,
        forall|i: int| 0 <= i < a.n - k ==> (#[trigger] r.1.m[i]) == a.m[i + k],
    decreases a.n - k,
{
    if k == a.n {
        let tracked hi = Arr::<u8> {
            m: Map::tracked_empty(),
            base: elem(a.base, k as int),
            n: 0nat,
        };
        (a, hi)
    } else {
        let tracked mut m = a.m;
        let last: int = a.n as int - 1;
        let tracked pt = m.tracked_remove(last);
        let tracked prefix = Arr::<u8> { m, base: a.base, n: (a.n - 1) as nat };
        let tracked (lo, mut hi) = split_arr(prefix, k);
        hi.m.tracked_insert(last - k as int, pt);
        let tracked hi2 = Arr::<u8> { m: hi.m, base: hi.base, n: (a.n - k) as nat };
        assert(hi2.wf()) by {
            assert(elem(hi2.base, last - k as int) == elem(a.base, last));
        };
        (lo, hi2)
    }
}

pub proof fn join_arr(tracked lo: Arr<u8>, tracked hi: Arr<u8>) -> (tracked a: Arr<u8>)
    requires
        lo.wf(),
        hi.wf(),
        hi.base == elem(lo.base, lo.n as int),
        lo.base.addr() + (lo.n + hi.n) <= usize::MAX + 1,
    ensures
        a.wf(),
        a.base == lo.base,
        a.n == lo.n + hi.n,
        forall|i: int| 0 <= i < lo.n ==> (#[trigger] a.m[i]) == lo.m[i],
        forall|i: int| 0 <= i < hi.n ==> (#[trigger] a.m[i + lo.n]) == hi.m[i],
    decreases hi.n,
{
    if hi.n == 0 {
        lo
    } else {
        let tracked mut hm = hi.m;
        let last: int = hi.n as int - 1;
        let tracked pt = hm.tracked_remove(last);
        let tracked hi_prev = Arr::<u8> { m: hm, base: hi.base, n: (hi.n - 1) as nat };
        let tracked mut joined = join_arr(lo, hi_prev);
        joined.m.tracked_insert((lo.n as int) + last, pt);
        let tracked res = Arr::<u8> { m: joined.m, base: lo.base, n: lo.n + hi.n };
        assert(res.wf()) by {
            assert(elem(lo.base, (lo.n as int) + last) == elem(hi.base, last));
        };
        res
    }
}

// ---------------------------------------------------------------------------
// Proof helpers for splitting/rejoining the malloc'd bzFile allocation
// ---------------------------------------------------------------------------

proof fn split_bzfile_raw(tracked raw: PointsToRaw, base: *mut u8) -> (tracked r: (
    PointsTo<BzFileMeta>,
    PointsTo<BzStream>,
    Arr<u8>,
))
    requires
        bzfile_layouts_ok(),
        base.addr() != 0,
        base.addr() as int % 8 == 0,
        base.addr() + BZFILE_TOTAL_SIZE < usize::MAX,
        base@.metadata == (),
        raw.is_range(base.addr() as int, BZFILE_TOTAL_SIZE as int),
        raw.provenance() == base@.provenance,
    ensures
        r.0.ptr() == bzfile_meta_ptr(base),
        r.0.is_uninit(),
        r.1.ptr() == bzfile_strm_ptr(base),
        r.1.is_uninit(),
        r.2.wf(),
        r.2.base == bzfile_buf_ptr(base),
        r.2.n == BZ_MAX_UNUSED as nat,
{
    let b = base.addr() as int;
    let tracked (meta_raw, rest1) = raw.split(Set::range(b, b + 24));
    assert(rest1.dom() =~= Set::range(b + 24, b + 5104));
    let tracked (strm_raw, buf_raw) = rest1.split(Set::range(b + 24, b + 104));
    assert(buf_raw.dom() =~= Set::range(b + 104, b + 5104));

    assert((b + 24) % 8 == 0) by (nonlinear_arith)
        requires b % 8 == 0;
    let tracked meta_pt = meta_raw.into_typed::<BzFileMeta>(base.addr());
    let tracked strm_pt = strm_raw.into_typed::<BzStream>((base.addr() + 24) as usize);
    let tracked buf_arr = carve::<u8>(buf_raw, bzfile_buf_ptr(base), BZ_MAX_UNUSED as nat);
    (meta_pt, strm_pt, buf_arr)
}

proof fn join_bzfile_raw(
    base: *mut u8,
    tracked meta_pt: PointsTo<BzFileMeta>,
    tracked strm_pt: PointsTo<BzStream>,
    tracked buf_arr: Arr<u8>,
) -> (tracked raw: PointsToRaw)
    requires
        bzfile_layouts_ok(),
        base.addr() != 0,
        base.addr() as int % 8 == 0,
        base.addr() + BZFILE_TOTAL_SIZE < usize::MAX,
        base@.metadata == (),
        meta_pt.ptr() == bzfile_meta_ptr(base),
        strm_pt.ptr() == bzfile_strm_ptr(base),
        buf_arr.wf(),
        buf_arr.base == bzfile_buf_ptr(base),
        buf_arr.n == BZ_MAX_UNUSED as nat,
    ensures
        raw.is_range(base.addr() as int, BZFILE_TOTAL_SIZE as int),
        raw.provenance() == base@.provenance,
{
    let b = base.addr() as int;
    let tracked mut m = meta_pt;
    let tracked mut s = strm_pt;
    m.leak_contents();
    s.leak_contents();
    let tracked meta_raw = m.into_raw();
    let tracked strm_raw = s.into_raw();
    let tracked buf_raw = uncarve::<u8>(buf_arr);
    let tracked rest = strm_raw.join(buf_raw);
    let tracked raw = meta_raw.join(rest);
    assert(raw.dom() =~= Set::range(b, b + 5104));
    raw
}

// ---------------------------------------------------------------------------
// BZ_SETERR helpers (bzlib.c:889-893)
// ---------------------------------------------------------------------------

#[inline(always)]
fn set_err_ptr(
    bzerror: *mut i32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    eee: i32,
)
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
            &&& final(bzerr_pt).unwrap().value() == eee
        },
        bzerror.addr() == 0 ==> *final(bzerr_pt) == *old(bzerr_pt),
{
    if bzerror.addr() != 0 {
        ptr_mut_write(bzerror, Tracked(bzerr_pt.tracked_borrow_mut()), eee);
    }
}

#[inline(always)]
fn set_err_both(
    bzerror: *mut i32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    meta_ptr: *mut BzFileMeta,
    Tracked(meta_pt): Tracked<&mut PointsTo<BzFileMeta>>,
    eee: i32,
)
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        old(meta_pt).ptr() == meta_ptr,
        old(meta_pt).is_init(),
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
            &&& final(bzerr_pt).unwrap().value() == eee
        },
        bzerror.addr() == 0 ==> *final(bzerr_pt) == *old(bzerr_pt),
        final(meta_pt).ptr() == meta_ptr,
        final(meta_pt).is_init(),
        final(meta_pt).value() == (BzFileMeta { lastErr: eee, ..old(meta_pt).value() }),
{
    if bzerror.addr() != 0 {
        ptr_mut_write(bzerror, Tracked(bzerr_pt.tracked_borrow_mut()), eee);
    }
    ptr_mut_ref(meta_ptr, Tracked(meta_pt)).lastErr = eee;
}

// ---------------------------------------------------------------------------
// myfeof (bzlib.c:907-913)
// ---------------------------------------------------------------------------

pub fn myfeof(f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: u8)
    requires
        f.addr() != 0,
        fp.ptr() == f,
    ensures
        r == BZ_TRUE || r == BZ_FALSE,
{
    let c: i32 = c_fgetc(f, Tracked(fp));
    if c == C_EOF {
        return BZ_TRUE;
    }
    let _ = c_ungetc(c, f, Tracked(fp));
    BZ_FALSE
}

// ---------------------------------------------------------------------------
// BZ2_bzWriteOpen (bzlib.c:917-960)
// ---------------------------------------------------------------------------

pub fn BZ2_bzWriteOpen(
    bzerror: *mut i32,
    f: *mut CFile,
    blockSize100k: i32,
    verbosity: i32,
    workFactor_in: i32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    Tracked(fp): Tracked<Option<&FilePerm>>,
) -> (res: (*mut u8, Tracked<Option<BzFilePerm>>))
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        f.addr() != 0 ==> {
            &&& fp.is_some()
            &&& fp.unwrap().ptr() == f
        },
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
        },
        res.0.addr() != 0 ==> {
            &&& res.1@.is_some()
            &&& bzfile_inv(res.0, res.1@.unwrap())
            &&& res.1@.unwrap().meta.value().handle == f
            &&& res.1@.unwrap().meta.value().writing == BZ_TRUE
        },
        res.0.addr() == 0 ==> res.1@.is_none(),
{
    set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_OK);

    if f.addr() == 0
        || (blockSize100k < 1 || blockSize100k > 9)
        || (workFactor_in < 0 || workFactor_in > 250)
        || (verbosity < 0 || verbosity > 4)
    {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_PARAM_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    if c_ferror(f, Tracked(fp.tracked_unwrap())) != 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_IO_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    if core::mem::size_of::<BzFileMeta>() != BZFILE_META_SIZE
        || core::mem::align_of::<BzFileMeta>() != 8
        || core::mem::size_of::<BzStream>() != BZFILE_STRM_SIZE
        || core::mem::align_of::<BzStream>() != 8
    {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_CONFIG_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    let (base, Tracked(raw)) = c_malloc(BZFILE_TOTAL_SIZE);
    if base.addr() == 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_MEM_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    let tracked (mut meta_pt, mut strm_pt, buf_arr) = split_bzfile_raw(raw, base);
    let meta_ptr: *mut BzFileMeta = base as *mut BzFileMeta;
    let strm_ptr: *mut BzStream = base.with_addr(base.addr() + BZFILE_STRM_OFF) as *mut BzStream;

    ptr_mut_write(
        meta_ptr,
        Tracked(&mut meta_pt),
        BzFileMeta {
            handle: f,
            bufN: 0,
            writing: BZ_TRUE,
            _pad0: [0; 3],
            lastErr: BZ_OK,
            initialisedOk: BZ_FALSE,
            _pad1: [0; 3],
        },
    );
    set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut meta_pt), BZ_OK);

    ptr_mut_write(
        strm_ptr,
        Tracked(&mut strm_pt),
        BzStream {
            next_in: core::ptr::null_mut(),
            avail_in: 0,
            total_in_lo32: 0,
            total_in_hi32: 0,
            next_out: core::ptr::null_mut(),
            avail_out: 0,
            total_out_lo32: 0,
            total_out_hi32: 0,
            state: core::ptr::null_mut(),
            bzalloc: AllocFn::default_alloc(),
            bzfree: FreeFn::default_free(),
            opaque: core::ptr::null_mut(),
        },
    );

    let tracked mut strm_opt: Option<PointsTo<BzStream>> = Some(strm_pt);
    let workFactor: i32 = if workFactor_in == 0 { 30 } else { workFactor_in };
    let (ret, Tracked(comp_opt)) =
        BZ2_bzCompressInit(strm_ptr, blockSize100k, verbosity, workFactor, Tracked(&mut strm_opt));
    if ret != BZ_OK {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut meta_pt), ret);
        let tracked full_raw = join_bzfile_raw(base, meta_pt, strm_opt.tracked_unwrap(), buf_arr);
        c_free(base, Tracked(full_raw));
        return (core::ptr::null_mut(), Tracked(None));
    }

    ptr_mut_ref(strm_ptr, Tracked(strm_opt.tracked_borrow_mut())).avail_in = 0;
    ptr_mut_ref(meta_ptr, Tracked(&mut meta_pt)).initialisedOk = BZ_TRUE;

    let tracked perm = BzFilePerm {
        meta: meta_pt,
        strm: strm_opt,
        buf: Some(buf_arr),
        comp: comp_opt,
        decomp: None,
        base,
    };
    (base, Tracked(Some(perm)))
}

// ---------------------------------------------------------------------------
// BZ2_bzWrite (bzlib.c:964-1010)
// ---------------------------------------------------------------------------

#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
pub fn BZ2_bzWrite(
    bzerror: *mut i32,
    b: *mut u8,
    buf: *mut u8,
    len: i32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    Tracked(bzf_perm): Tracked<&mut Option<BzFilePerm>>,
    Tracked(fp): Tracked<Option<&FilePerm>>,
    Tracked(in_arr): Tracked<Option<&Arr<u8>>>,
)
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        b.addr() != 0 ==> {
            &&& old(bzf_perm).is_some()
            &&& bzfile_inv(b, old(bzf_perm).unwrap())
            &&& fp.is_some()
            &&& fp.unwrap().ptr() == old(bzf_perm).unwrap().meta.value().handle
            &&& (old(bzf_perm).unwrap().meta.value().writing != 0 && len == 0)
                ==> old(bzf_perm).unwrap().strm.unwrap().value().avail_in == 0
        },
        (b.addr() != 0 && buf.addr() != 0 && len > 0) ==> {
            &&& in_arr.is_some()
            &&& in_arr.unwrap().wf()
            &&& in_arr.unwrap().base == buf
            &&& in_arr.unwrap().base.addr() + in_arr.unwrap().n < usize::MAX
            &&& (len as nat) == in_arr.unwrap().n
            &&& forall|k: int| 0 <= k < len ==> (#[trigger] in_arr.unwrap().m[k]).is_init()
        },
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
        },
        b.addr() != 0 ==> {
            &&& final(bzf_perm).is_some()
            &&& bzfile_inv(b, final(bzf_perm).unwrap())
            &&& final(bzf_perm).unwrap().meta.value().handle
                == old(bzf_perm).unwrap().meta.value().handle
        },
{
    if b.addr() == 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_OK);
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_PARAM_ERROR);
        return;
    }

    let tracked p: &mut BzFilePerm = bzf_perm.tracked_borrow_mut();
    let meta_ptr: *mut BzFileMeta = b as *mut BzFileMeta;
    let strm_ptr: *mut BzStream = b.with_addr(b.addr() + BZFILE_STRM_OFF) as *mut BzStream;
    let buf_ptr: *mut u8 = b.with_addr(b.addr() + BZFILE_BUF_OFF);

    set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);

    if buf.addr() == 0 || len < 0 {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_PARAM_ERROR);
        return;
    }

    if ptr_ref(meta_ptr, Tracked(&p.meta)).writing == 0 {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_SEQUENCE_ERROR);
        return;
    }

    let handle: *mut CFile = ptr_ref(meta_ptr, Tracked(&p.meta)).handle;
    let tracked fperm: &FilePerm = fp.tracked_unwrap();

    if c_ferror(handle, Tracked(fperm)) != 0 {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_IO_ERROR);
        return;
    }

    if len == 0 {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);
        return;
    }

    {
        let sref: &mut BzStream = ptr_mut_ref(strm_ptr, Tracked(p.strm.tracked_borrow_mut()));
        sref.avail_in = len as u32;
        sref.next_in = buf as *mut i8;
    }

    let tracked inp_ref: &Arr<u8> = in_arr.tracked_unwrap();

    loop
        invariant
            malloc_block(b, BZFILE_TOTAL_SIZE as int),
            bzfile_layouts_ok(),
            b.addr() != 0,
            b.addr() as int % 8 == 0,
            b.addr() + BZFILE_TOTAL_SIZE < usize::MAX,
            b@.metadata == (),
            old(bzf_perm).is_some(),
            old(bzf_perm).unwrap().meta.is_init(),
            old(bzf_perm).unwrap().meta.value().handle == handle,
            p.base == b,
            meta_ptr == bzfile_meta_ptr(b),
            strm_ptr == bzfile_strm_ptr(b),
            buf_ptr == bzfile_buf_ptr(b),
            p.meta.ptr() == meta_ptr,
            p.meta.is_init(),
            p.meta.value().handle == handle,
            p.meta.value().handle.addr() != 0,
            p.meta.value().writing != 0,
            p.meta.value().initialisedOk == BZ_TRUE,
            fperm.ptr() == handle,
            p.strm.is_some(),
            p.strm.unwrap().ptr() == strm_ptr,
            p.strm.unwrap().is_init(),
            p.comp.is_some(),
            comp_inv(strm_ptr, p.comp.unwrap()),
            p.strm.unwrap().value().state == p.comp.unwrap().sp.ptr() as *mut c_void,
            p.decomp.is_none(),
            p.buf.is_some(),
            p.buf.unwrap().wf(),
            p.buf.unwrap().base == buf_ptr,
            p.buf.unwrap().n == BZ_MAX_UNUSED as nat,
            comp_in_ok(p.strm.unwrap().value(), *inp_ref),
            p.strm.unwrap().value().avail_in <= len as u32,
            len > 0,
            bzerror.addr() != 0 ==> {
                &&& bzerr_pt.is_some()
                &&& bzerr_pt.unwrap().ptr() == bzerror
            },
    {
        {
            let sref: &mut BzStream = ptr_mut_ref(strm_ptr, Tracked(p.strm.tracked_borrow_mut()));
            sref.avail_out = BZ_MAX_UNUSED as u32;
            sref.next_out = buf_ptr as *mut i8;
        }
        assert(comp_out_ok(p.strm.unwrap().value(), p.buf.unwrap()));

        let ret: i32 = BZ2_bzCompress(
            strm_ptr,
            BZ_RUN,
            Tracked(&mut p.strm),
            Tracked(&mut p.comp),
            Tracked(inp_ref),
            Tracked(p.buf.tracked_borrow_mut()),
        );
        if ret != BZ_RUN_OK {
            let err: i32 =
                if ret == BZ_OK || ret == BZ_STREAM_END { BZ_SEQUENCE_ERROR } else { ret };
            set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), err);
            return;
        }

        let avail_out: u32 = ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow())).avail_out;
        if avail_out < BZ_MAX_UNUSED as u32 {
            let n: usize = (BZ_MAX_UNUSED as u32 - avail_out) as usize;
            let n2: usize = c_fwrite(
                buf_ptr as *const u8,
                n,
                handle,
                Tracked(p.buf.tracked_borrow()),
                Tracked(fperm),
            );
            if n != n2 || c_ferror(handle, Tracked(fperm)) != 0 {
                set_err_both(
                    bzerror,
                    Tracked(bzerr_pt),
                    meta_ptr,
                    Tracked(&mut p.meta),
                    BZ_IO_ERROR,
                );
                return;
            }
        }

        if ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow())).avail_in == 0 {
            set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);
            return;
        }
    }
}

// ---------------------------------------------------------------------------
// BZ2_bzWriteClose64 (bzlib.c:1021-1086)
// ---------------------------------------------------------------------------

#[inline(always)]
fn write_opt_u32(
    p: *mut u32,
    Tracked(pt): Tracked<&mut Option<PointsTo<u32>>>,
    v: u32,
)
    requires
        p.addr() != 0 ==> {
            &&& old(pt).is_some()
            &&& old(pt).unwrap().ptr() == p
        },
    ensures
        p.addr() != 0 ==> {
            &&& final(pt).is_some()
            &&& final(pt).unwrap().ptr() == p
            &&& final(pt).unwrap().is_init()
            &&& final(pt).unwrap().value() == v
        },
        p.addr() == 0 ==> *final(pt) == *old(pt),
{
    if p.addr() != 0 {
        ptr_mut_write(p, Tracked(pt.tracked_borrow_mut()), v);
    }
}

#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
pub fn BZ2_bzWriteClose64(
    bzerror: *mut i32,
    b: *mut u8,
    abandon: i32,
    nbytes_in_lo32: *mut u32,
    nbytes_in_hi32: *mut u32,
    nbytes_out_lo32: *mut u32,
    nbytes_out_hi32: *mut u32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    Tracked(bzf_perm): Tracked<&mut Option<BzFilePerm>>,
    Tracked(fp): Tracked<Option<&FilePerm>>,
    Tracked(in_lo_pt): Tracked<&mut Option<PointsTo<u32>>>,
    Tracked(in_hi_pt): Tracked<&mut Option<PointsTo<u32>>>,
    Tracked(out_lo_pt): Tracked<&mut Option<PointsTo<u32>>>,
    Tracked(out_hi_pt): Tracked<&mut Option<PointsTo<u32>>>,
)
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        b.addr() != 0 ==> {
            &&& old(bzf_perm).is_some()
            &&& bzfile_inv(b, old(bzf_perm).unwrap())
            &&& fp.is_some()
            &&& fp.unwrap().ptr() == old(bzf_perm).unwrap().meta.value().handle
        },
        nbytes_in_lo32.addr() != 0 ==> old(in_lo_pt).is_some() && old(in_lo_pt).unwrap().ptr() == nbytes_in_lo32,
        nbytes_in_hi32.addr() != 0 ==> old(in_hi_pt).is_some() && old(in_hi_pt).unwrap().ptr() == nbytes_in_hi32,
        nbytes_out_lo32.addr() != 0 ==> old(out_lo_pt).is_some() && old(out_lo_pt).unwrap().ptr() == nbytes_out_lo32,
        nbytes_out_hi32.addr() != 0 ==> old(out_hi_pt).is_some() && old(out_hi_pt).unwrap().ptr() == nbytes_out_hi32,
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
        },
        (b.addr() != 0 && final(bzf_perm).is_some()) ==> bzfile_inv(b, final(bzf_perm).unwrap()),
{
    if b.addr() == 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_OK);
        return;
    }

    let meta_ptr: *mut BzFileMeta = b as *mut BzFileMeta;
    let strm_ptr: *mut BzStream = b.with_addr(b.addr() + BZFILE_STRM_OFF) as *mut BzStream;
    let buf_ptr: *mut u8 = b.with_addr(b.addr() + BZFILE_BUF_OFF);
    let tracked fperm: &FilePerm = fp.tracked_unwrap();

    {
        let tracked p: &mut BzFilePerm = bzf_perm.tracked_borrow_mut();

        if ptr_ref(meta_ptr, Tracked(&p.meta)).writing == 0 {
            set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_SEQUENCE_ERROR);
            return;
        }

        let handle: *mut CFile = ptr_ref(meta_ptr, Tracked(&p.meta)).handle;

        if abandon == 0 && c_ferror(handle, Tracked(fperm)) != 0 {
            set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_IO_ERROR);
            return;
        }

        write_opt_u32(nbytes_in_lo32, Tracked(in_lo_pt), 0);
        write_opt_u32(nbytes_in_hi32, Tracked(in_hi_pt), 0);
        write_opt_u32(nbytes_out_lo32, Tracked(out_lo_pt), 0);
        write_opt_u32(nbytes_out_hi32, Tracked(out_hi_pt), 0);

        if abandon == 0 && ptr_ref(meta_ptr, Tracked(&p.meta)).lastErr == BZ_OK {
            loop
                invariant
                    malloc_block(b, BZFILE_TOTAL_SIZE as int),
                    bzfile_layouts_ok(),
                    b.addr() != 0,
                    b.addr() as int % 8 == 0,
                    b.addr() + BZFILE_TOTAL_SIZE < usize::MAX,
                    b@.metadata == (),
                    p.base == b,
                    meta_ptr == bzfile_meta_ptr(b),
                    strm_ptr == bzfile_strm_ptr(b),
                    buf_ptr == bzfile_buf_ptr(b),
                    p.meta.ptr() == meta_ptr,
                    p.meta.is_init(),
                    p.meta.value().handle == handle,
                    p.meta.value().handle.addr() != 0,
                    p.meta.value().writing != 0,
                    p.meta.value().initialisedOk == BZ_TRUE,
                    p.meta.value().lastErr == BZ_OK,
                    fperm.ptr() == handle,
                    p.strm.is_some(),
                    p.strm.unwrap().ptr() == strm_ptr,
                    p.strm.unwrap().is_init(),
                    p.strm.unwrap().value().avail_in == 0,
                    p.comp.is_some(),
                    comp_inv(strm_ptr, p.comp.unwrap()),
                    p.strm.unwrap().value().state == p.comp.unwrap().sp.ptr() as *mut c_void,
                    p.decomp.is_none(),
                    p.buf.is_some(),
                    p.buf.unwrap().wf(),
                    p.buf.unwrap().base == buf_ptr,
                    p.buf.unwrap().n == BZ_MAX_UNUSED as nat,
                    bzerror.addr() != 0 ==> {
                        &&& bzerr_pt.is_some()
                        &&& bzerr_pt.unwrap().ptr() == bzerror
                    },
            {
                let empty_base: *mut u8 = core::ptr::null_mut();
                {
                    let sref: &mut BzStream = ptr_mut_ref(strm_ptr, Tracked(p.strm.tracked_borrow_mut()));
                    sref.next_in = empty_base as *mut i8;
                    sref.avail_out = BZ_MAX_UNUSED as u32;
                    sref.next_out = buf_ptr as *mut i8;
                }
                let tracked empty_in: Arr<u8> = Arr::<u8> {
                    m: Map::tracked_empty(),
                    base: empty_base,
                    n: 0nat,
                };
                assert(comp_in_ok(p.strm.unwrap().value(), empty_in));
                assert(comp_out_ok(p.strm.unwrap().value(), p.buf.unwrap()));

                let ret: i32 = BZ2_bzCompress(
                    strm_ptr,
                    BZ_FINISH,
                    Tracked(&mut p.strm),
                    Tracked(&mut p.comp),
                    Tracked(&empty_in),
                    Tracked(p.buf.tracked_borrow_mut()),
                );
                if ret != BZ_FINISH_OK && ret != BZ_STREAM_END {
                    set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), ret);
                    return;
                }

                let avail_out: u32 = ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow())).avail_out;
                if avail_out < BZ_MAX_UNUSED as u32 {
                    let n: usize = (BZ_MAX_UNUSED as u32 - avail_out) as usize;
                    let n2: usize = c_fwrite(
                        buf_ptr as *const u8,
                        n,
                        handle,
                        Tracked(p.buf.tracked_borrow()),
                        Tracked(fperm),
                    );
                    if n != n2 || c_ferror(handle, Tracked(fperm)) != 0 {
                        set_err_both(
                            bzerror,
                            Tracked(bzerr_pt),
                            meta_ptr,
                            Tracked(&mut p.meta),
                            BZ_IO_ERROR,
                        );
                        return;
                    }
                }

                if ret == BZ_STREAM_END {
                    break;
                }
            }
        }

        if abandon == 0 && c_ferror(handle, Tracked(fperm)) == 0 {
            let _ = c_fflush(handle, Tracked(fperm));
            if c_ferror(handle, Tracked(fperm)) != 0 {
                set_err_both(
                    bzerror,
                    Tracked(bzerr_pt),
                    meta_ptr,
                    Tracked(&mut p.meta),
                    BZ_IO_ERROR,
                );
                return;
            }
        }

        let sref: &BzStream = ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow()));
        write_opt_u32(nbytes_in_lo32, Tracked(in_lo_pt), sref.total_in_lo32);
        write_opt_u32(nbytes_in_hi32, Tracked(in_hi_pt), sref.total_in_hi32);
        write_opt_u32(nbytes_out_lo32, Tracked(out_lo_pt), sref.total_out_lo32);
        write_opt_u32(nbytes_out_hi32, Tracked(out_hi_pt), sref.total_out_hi32);

        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);
    }

    // Ownership transfer: tear down compressor state and free bzFile.
    let tracked mut p = bzf_perm.tracked_take();
    let _ = BZ2_bzCompressEnd(strm_ptr, Tracked(&mut p.strm), Tracked(&mut p.comp));
    let tracked full_raw = join_bzfile_raw(b, p.meta, p.strm.tracked_unwrap(), p.buf.tracked_unwrap());
    c_free(b, Tracked(full_raw));
}

// ---------------------------------------------------------------------------
// BZ2_bzReadOpen (bzlib.c:1091-1143)
// ---------------------------------------------------------------------------

pub fn BZ2_bzReadOpen(
    bzerror: *mut i32,
    f: *mut CFile,
    verbosity: i32,
    small: i32,
    unused: *mut u8,
    nUnused: i32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    Tracked(fp): Tracked<Option<&FilePerm>>,
    Tracked(unused_arr): Tracked<Option<&Arr<u8>>>,
) -> (res: (*mut u8, Tracked<Option<BzFilePerm>>))
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        f.addr() != 0 ==> {
            &&& fp.is_some()
            &&& fp.unwrap().ptr() == f
        },
        (unused.addr() != 0 && 0 < nUnused && nUnused <= BZ_MAX_UNUSED) ==> {
            &&& unused_arr.is_some()
            &&& unused_arr.unwrap().wf()
            &&& unused_arr.unwrap().base == unused
            &&& (nUnused as nat) <= unused_arr.unwrap().n
            &&& forall|k: int| 0 <= k < nUnused ==> (#[trigger] unused_arr.unwrap().m[k]).is_init()
        },
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
        },
        res.0.addr() != 0 ==> {
            &&& res.1@.is_some()
            &&& bzfile_inv(res.0, res.1@.unwrap())
            &&& res.1@.unwrap().meta.value().handle == f
            &&& res.1@.unwrap().meta.value().writing == BZ_FALSE
        },
        res.0.addr() == 0 ==> res.1@.is_none(),
{
    set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_OK);

    if f.addr() == 0
        || (small != 0 && small != 1)
        || (verbosity < 0 || verbosity > 4)
        || (unused.addr() == 0 && nUnused != 0)
        || (unused.addr() != 0 && (nUnused < 0 || nUnused > BZ_MAX_UNUSED))
    {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_PARAM_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    if c_ferror(f, Tracked(fp.tracked_unwrap())) != 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_IO_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    if core::mem::size_of::<BzFileMeta>() != BZFILE_META_SIZE
        || core::mem::align_of::<BzFileMeta>() != 8
        || core::mem::size_of::<BzStream>() != BZFILE_STRM_SIZE
        || core::mem::align_of::<BzStream>() != 8
    {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_CONFIG_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    let (base, Tracked(raw)) = c_malloc(BZFILE_TOTAL_SIZE);
    if base.addr() == 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_MEM_ERROR);
        return (core::ptr::null_mut(), Tracked(None));
    }

    let tracked (mut meta_pt, mut strm_pt, mut buf_arr) = split_bzfile_raw(raw, base);
    let meta_ptr: *mut BzFileMeta = base as *mut BzFileMeta;
    let strm_ptr: *mut BzStream = base.with_addr(base.addr() + BZFILE_STRM_OFF) as *mut BzStream;
    let buf_ptr: *mut u8 = base.with_addr(base.addr() + BZFILE_BUF_OFF);

    ptr_mut_write(
        meta_ptr,
        Tracked(&mut meta_pt),
        BzFileMeta {
            handle: f,
            bufN: 0,
            writing: BZ_FALSE,
            _pad0: [0; 3],
            lastErr: BZ_OK,
            initialisedOk: BZ_FALSE,
            _pad1: [0; 3],
        },
    );
    set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut meta_pt), BZ_OK);

    ptr_mut_write(
        strm_ptr,
        Tracked(&mut strm_pt),
        BzStream {
            next_in: core::ptr::null_mut(),
            avail_in: 0,
            total_in_lo32: 0,
            total_in_hi32: 0,
            next_out: core::ptr::null_mut(),
            avail_out: 0,
            total_out_lo32: 0,
            total_out_hi32: 0,
            state: core::ptr::null_mut(),
            bzalloc: AllocFn::default_alloc(),
            bzfree: FreeFn::default_free(),
            opaque: core::ptr::null_mut(),
        },
    );

    let mut rem: i32 = nUnused;
    while rem > 0
        invariant
            0 <= rem <= nUnused,
            nUnused <= BZ_MAX_UNUSED,
            rem > 0 ==> {
                &&& unused.addr() != 0
                &&& unused_arr.is_some()
                &&& unused_arr.unwrap().wf()
                &&& unused_arr.unwrap().base == unused
                &&& (nUnused as nat) <= unused_arr.unwrap().n
                &&& forall|k: int| 0 <= k < nUnused ==> (#[trigger] unused_arr.unwrap().m[k]).is_init()
            },
            meta_pt.ptr() == meta_ptr,
            meta_pt.is_init(),
            meta_pt.value().handle == f,
            meta_pt.value().writing == BZ_FALSE,
            meta_pt.value().lastErr == BZ_OK,
            meta_pt.value().bufN == nUnused - rem,
            buf_arr.wf(),
            buf_arr.base == buf_ptr,
            buf_arr.n == BZ_MAX_UNUSED as nat,
            forall|k: int| 0 <= k < meta_pt.value().bufN ==> (#[trigger] buf_arr.m[k]).is_init(),
        decreases rem,
    {
        let idx: usize = ptr_ref(meta_ptr, Tracked(&meta_pt)).bufN as usize;
        let b: u8 = rd(unused, idx, Tracked(unused_arr.tracked_unwrap()));
        wr(buf_ptr, idx, b, Tracked(&mut buf_arr));
        ptr_mut_ref(meta_ptr, Tracked(&mut meta_pt)).bufN = (idx as i32) + 1;
        rem = rem - 1;
    }

    let tracked mut strm_opt: Option<PointsTo<BzStream>> = Some(strm_pt);
    let (ret, Tracked(decomp_opt)) =
        BZ2_bzDecompressInit(strm_ptr, verbosity, small, Tracked(&mut strm_opt));
    if ret != BZ_OK {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut meta_pt), ret);
        let tracked full_raw = join_bzfile_raw(base, meta_pt, strm_opt.tracked_unwrap(), buf_arr);
        c_free(base, Tracked(full_raw));
        return (core::ptr::null_mut(), Tracked(None));
    }

    let bn: i32 = ptr_ref(meta_ptr, Tracked(&meta_pt)).bufN;
    {
        let sref: &mut BzStream = ptr_mut_ref(strm_ptr, Tracked(strm_opt.tracked_borrow_mut()));
        sref.avail_in = bn as u32;
        sref.next_in = buf_ptr as *mut i8;
    }
    ptr_mut_ref(meta_ptr, Tracked(&mut meta_pt)).initialisedOk = BZ_TRUE;

    let tracked perm = BzFilePerm {
        meta: meta_pt,
        strm: strm_opt,
        buf: Some(buf_arr),
        comp: None,
        decomp: decomp_opt,
        base,
    };
    (base, Tracked(Some(perm)))
}

// ---------------------------------------------------------------------------
// BZ2_bzReadClose (bzlib.c:1147-1161)
// ---------------------------------------------------------------------------

pub fn BZ2_bzReadClose(
    bzerror: *mut i32,
    b: *mut u8,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    Tracked(bzf_perm): Tracked<&mut Option<BzFilePerm>>,
)
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        b.addr() != 0 ==> {
            &&& old(bzf_perm).is_some()
            &&& bzfile_inv(b, old(bzf_perm).unwrap())
        },
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
        },
        (b.addr() != 0 && final(bzf_perm).is_some()) ==> bzfile_inv(b, final(bzf_perm).unwrap()),
{
    if b.addr() == 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_OK);
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_OK);
        return;
    }

    let meta_ptr: *mut BzFileMeta = b as *mut BzFileMeta;
    let strm_ptr: *mut BzStream = b.with_addr(b.addr() + BZFILE_STRM_OFF) as *mut BzStream;

    {
        let tracked p: &mut BzFilePerm = bzf_perm.tracked_borrow_mut();
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);

        if ptr_ref(meta_ptr, Tracked(&p.meta)).writing != 0 {
            set_err_both(
                bzerror,
                Tracked(bzerr_pt),
                meta_ptr,
                Tracked(&mut p.meta),
                BZ_SEQUENCE_ERROR,
            );
            return;
        }
    }

    let tracked mut p = bzf_perm.tracked_take();
    if ptr_ref(meta_ptr, Tracked(&p.meta)).initialisedOk != 0 {
        let _ = BZ2_bzDecompressEnd(strm_ptr, Tracked(&mut p.strm), Tracked(&mut p.decomp));
    }
    let tracked full_raw = join_bzfile_raw(b, p.meta, p.strm.tracked_unwrap(), p.buf.tracked_unwrap());
    c_free(b, Tracked(full_raw));
}

// ---------------------------------------------------------------------------
// BZ2_bzRead (bzlib.c:1165-1219)
// ---------------------------------------------------------------------------

#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
pub fn BZ2_bzRead(
    bzerror: *mut i32,
    b: *mut u8,
    buf: *mut u8,
    len: i32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    Tracked(bzf_perm): Tracked<&mut Option<BzFilePerm>>,
    Tracked(fp): Tracked<Option<&FilePerm>>,
    Tracked(out_arr): Tracked<&mut Option<Arr<u8>>>,
) -> (r: i32)
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        b.addr() != 0 ==> {
            &&& old(bzf_perm).is_some()
            &&& bzfile_inv(b, old(bzf_perm).unwrap())
            &&& fp.is_some()
            &&& fp.unwrap().ptr() == old(bzf_perm).unwrap().meta.value().handle
            &&& (old(bzf_perm).unwrap().meta.value().writing == 0 ==> (
                old(bzf_perm).unwrap().meta.value().lastErr == BZ_OK
                || old(bzf_perm).unwrap().meta.value().lastErr == BZ_STREAM_END
            ))
        },
        (b.addr() != 0 && buf.addr() != 0 && len > 0) ==> {
            &&& old(out_arr).is_some()
            &&& old(out_arr).unwrap().wf()
            &&& old(out_arr).unwrap().base == buf
            &&& old(out_arr).unwrap().base.addr() + old(out_arr).unwrap().n < usize::MAX
            &&& (len as nat) <= old(out_arr).unwrap().n
        },
    ensures
        b.addr() != 0 ==> final(bzf_perm).unwrap().meta.value().writing == old(bzf_perm).unwrap().meta.value().writing,
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
        },
        b.addr() != 0 ==> {
            &&& final(bzf_perm).is_some()
            &&& bzfile_inv(b, final(bzf_perm).unwrap())
            &&& final(bzf_perm).unwrap().meta.value().handle
                == old(bzf_perm).unwrap().meta.value().handle
        },
        0 <= r,
        len >= 0 ==> r <= len,
        (b.addr() != 0 && buf.addr() != 0 && len > 0) ==> {
            &&& final(out_arr).is_some()
            &&& final(out_arr).unwrap().wf()
            &&& final(out_arr).unwrap().base == old(out_arr).unwrap().base
            &&& final(out_arr).unwrap().n == old(out_arr).unwrap().n
            &&& forall|k: int| 0 <= k < r ==> (#[trigger] final(out_arr).unwrap().m[k]).is_init()
        },
{
    if b.addr() == 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_OK);
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_PARAM_ERROR);
        return 0;
    }

    let tracked p: &mut BzFilePerm = bzf_perm.tracked_borrow_mut();
    let meta_ptr: *mut BzFileMeta = b as *mut BzFileMeta;
    let strm_ptr: *mut BzStream = b.with_addr(b.addr() + BZFILE_STRM_OFF) as *mut BzStream;
    let buf_ptr: *mut u8 = b.with_addr(b.addr() + BZFILE_BUF_OFF);

    set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);

    if buf.addr() == 0 || len < 0 {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_PARAM_ERROR);
        return 0;
    }

    if ptr_ref(meta_ptr, Tracked(&p.meta)).writing != 0 {
        set_err_both(
            bzerror,
            Tracked(bzerr_pt),
            meta_ptr,
            Tracked(&mut p.meta),
            BZ_SEQUENCE_ERROR,
        );
        return 0;
    }

    if len == 0 {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);
        return 0;
    }

    {
        let sref: &mut BzStream = ptr_mut_ref(strm_ptr, Tracked(p.strm.tracked_borrow_mut()));
        sref.avail_out = len as u32;
        sref.next_out = buf as *mut i8;
    }

    let handle: *mut CFile = ptr_ref(meta_ptr, Tracked(&p.meta)).handle;
    let tracked fperm: &FilePerm = fp.tracked_unwrap();
    let ghost out_len: nat = len as nat;
    let ghost orig_out_n: nat = out_arr.unwrap().n;
    let tracked out_lo: &mut Arr<u8> = out_arr.tracked_borrow_mut();
    let tracked out_hi: Arr<u8> = split_arr_mut(out_lo, out_len);

    assert(decomp_out_ok(p.strm.unwrap().value(), *out_lo));

    loop
        invariant
            malloc_block(b, BZFILE_TOTAL_SIZE as int),
            bzfile_layouts_ok(),
            b.addr() != 0,
            b.addr() as int % 8 == 0,
            b.addr() + BZFILE_TOTAL_SIZE < usize::MAX,
            b@.metadata == (),
            old(bzf_perm).is_some(),
            old(bzf_perm).unwrap().meta.is_init(),
            old(bzf_perm).unwrap().meta.value().handle == handle,
            old(out_arr).is_some(),
            old(out_arr).unwrap().base == buf,
            old(out_arr).unwrap().n == orig_out_n,
            buf.addr() + orig_out_n < usize::MAX,
            p.base == b,
            meta_ptr == bzfile_meta_ptr(b),
            strm_ptr == bzfile_strm_ptr(b),
            buf_ptr == bzfile_buf_ptr(b),
            p.meta.ptr() == meta_ptr,
            p.meta.is_init(),
            p.meta.value().handle == handle,
            p.meta.value().handle.addr() != 0,
            p.meta.value().writing == 0,
            p.meta.value().initialisedOk == BZ_TRUE,
            0 <= p.meta.value().bufN <= BZ_MAX_UNUSED,
            fperm.ptr() == handle,
            p.strm.is_some(),
            p.strm.unwrap().ptr() == strm_ptr,
            p.strm.unwrap().is_init(),
            p.decomp.is_some(),
            decomp_inv(strm_ptr, p.strm.unwrap(), p.decomp.unwrap()),
            p.comp.is_none(),
            p.buf.is_some(),
            p.buf.unwrap().wf(),
            p.buf.unwrap().base == buf_ptr,
            p.buf.unwrap().n == BZ_MAX_UNUSED as nat,
            p.strm.unwrap().value().avail_in <= p.meta.value().bufN as u32,
            (p.strm.unwrap().value().next_in as *mut u8) == elem(
                p.buf.unwrap().base,
                p.meta.value().bufN as int - p.strm.unwrap().value().avail_in as int,
            ),
            forall|k: int| 0 <= k < p.meta.value().bufN ==> (#[trigger] p.buf.unwrap().m[k]).is_init(),
            decomp_out_ok(p.strm.unwrap().value(), *out_lo),
            out_lo.base == buf,
            out_lo.n == out_len,
            out_hi.wf(),
            out_hi.base == elem(buf, out_len as int),
            out_hi.n == (orig_out_n - out_len) as nat,
            out_len == len as nat,
            len > 0,
            forall|k: int|
                0 <= k < (out_len - p.strm.unwrap().value().avail_out) ==> (#[trigger] out_lo.m[k]).is_init(),
            bzerror.addr() != 0 ==> {
                &&& bzerr_pt.is_some()
                &&& bzerr_pt.unwrap().ptr() == bzerror
            },
    {
        if c_ferror(handle, Tracked(fperm)) != 0 {
            set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_IO_ERROR);
            proof { join_arr_mut(out_lo, out_hi); }
            return 0;
        }

        if ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow())).avail_in == 0
            && myfeof(handle, Tracked(fperm)) == BZ_FALSE
        {
            let n: usize = c_fread(
                buf_ptr,
                BZ_MAX_UNUSED as usize,
                handle,
                Tracked(p.buf.tracked_borrow_mut()),
                Tracked(fperm),
            );
            if c_ferror(handle, Tracked(fperm)) != 0 {
                set_err_both(
                    bzerror,
                    Tracked(bzerr_pt),
                    meta_ptr,
                    Tracked(&mut p.meta),
                    BZ_IO_ERROR,
                );
                proof { join_arr_mut(out_lo, out_hi); }
                return 0;
            }
            ptr_mut_ref(meta_ptr, Tracked(&mut p.meta)).bufN = n as i32;
            {
                let sref: &mut BzStream = ptr_mut_ref(strm_ptr, Tracked(p.strm.tracked_borrow_mut()));
                sref.avail_in = n as u32;
                sref.next_in = buf_ptr as *mut i8;
            }
        }

        let ghost prev_avail_out = p.strm.unwrap().value().avail_out;
        let ghost bn = p.meta.value().bufN as nat;
        let tracked buf_full = p.buf.tracked_take();
        let tracked (buf_in, buf_tail) = split_arr(buf_full, bn);
        assert(decomp_in_ok(p.strm.unwrap().value(), buf_in));

        let ret: i32 = BZ2_bzDecompress(
            strm_ptr,
            Tracked(&mut p.strm),
            Tracked(&mut p.decomp),
            Tracked(&buf_in),
            Tracked(out_lo),
        );
        proof { p.buf = Some(join_arr(buf_in, buf_tail)); }

        assert forall|k: int|
            0 <= k < (out_len - p.strm.unwrap().value().avail_out)
        implies (#[trigger] out_lo.m[k]).is_init() by {
            if k < (out_len - prev_avail_out) {
                assert(out_lo.m[k].is_init());
            }
        };

        if ret != BZ_OK && ret != BZ_STREAM_END {
            set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), ret);
            proof { join_arr_mut(out_lo, out_hi); }
            return 0;
        }

        let avail_in: u32 = ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow())).avail_in;
        let avail_out: u32 = ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow())).avail_out;

        if ret == BZ_OK && myfeof(handle, Tracked(fperm)) != BZ_FALSE && avail_in == 0 && avail_out > 0 {
            set_err_both(
                bzerror,
                Tracked(bzerr_pt),
                meta_ptr,
                Tracked(&mut p.meta),
                BZ_UNEXPECTED_EOF,
            );
            proof { join_arr_mut(out_lo, out_hi); }
            return 0;
        }

        if ret == BZ_STREAM_END {
            set_err_both(
                bzerror,
                Tracked(bzerr_pt),
                meta_ptr,
                Tracked(&mut p.meta),
                BZ_STREAM_END,
            );
            proof { join_arr_mut(out_lo, out_hi); }
            return len - (avail_out as i32);
        }

        if avail_out == 0 {
            set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);
            proof { join_arr_mut(out_lo, out_hi); }
            return len;
        }
    }
}

// ---------------------------------------------------------------------------
// BZ2_bzReadGetUnused (bzlib.c:1223-1241)
// ---------------------------------------------------------------------------

pub fn BZ2_bzReadGetUnused(
    bzerror: *mut i32,
    b: *mut u8,
    unused: *mut *mut c_void,
    nUnused: *mut i32,
    Tracked(bzerr_pt): Tracked<&mut Option<PointsTo<i32>>>,
    Tracked(bzf_perm): Tracked<&mut Option<BzFilePerm>>,
    Tracked(unused_pt): Tracked<&mut Option<PointsTo<*mut c_void>>>,
    Tracked(nunused_pt): Tracked<&mut Option<PointsTo<i32>>>,
)
    requires
        bzerror.addr() != 0 ==> {
            &&& old(bzerr_pt).is_some()
            &&& old(bzerr_pt).unwrap().ptr() == bzerror
        },
        b.addr() != 0 ==> {
            &&& old(bzf_perm).is_some()
            &&& bzfile_inv(b, old(bzf_perm).unwrap())
        },
        unused.addr() != 0 ==> {
            &&& old(unused_pt).is_some()
            &&& old(unused_pt).unwrap().ptr() == unused
        },
        nUnused.addr() != 0 ==> {
            &&& old(nunused_pt).is_some()
            &&& old(nunused_pt).unwrap().ptr() == nUnused
        },
    ensures
        bzerror.addr() != 0 ==> {
            &&& final(bzerr_pt).is_some()
            &&& final(bzerr_pt).unwrap().ptr() == bzerror
            &&& final(bzerr_pt).unwrap().is_init()
        },
        b.addr() != 0 ==> {
            &&& final(bzf_perm).is_some()
            &&& bzfile_inv(b, final(bzf_perm).unwrap())
        },
{
    if b.addr() == 0 {
        set_err_ptr(bzerror, Tracked(bzerr_pt), BZ_PARAM_ERROR);
        return;
    }

    let tracked p: &mut BzFilePerm = bzf_perm.tracked_borrow_mut();
    let meta_ptr: *mut BzFileMeta = b as *mut BzFileMeta;
    let strm_ptr: *mut BzStream = b.with_addr(b.addr() + BZFILE_STRM_OFF) as *mut BzStream;

    if ptr_ref(meta_ptr, Tracked(&p.meta)).lastErr != BZ_STREAM_END {
        set_err_both(
            bzerror,
            Tracked(bzerr_pt),
            meta_ptr,
            Tracked(&mut p.meta),
            BZ_SEQUENCE_ERROR,
        );
        return;
    }

    if unused.addr() == 0 || nUnused.addr() == 0 {
        set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_PARAM_ERROR);
        return;
    }

    set_err_both(bzerror, Tracked(bzerr_pt), meta_ptr, Tracked(&mut p.meta), BZ_OK);
    let sref: &BzStream = ptr_ref(strm_ptr, Tracked(p.strm.tracked_borrow()));
    ptr_mut_write(nUnused, Tracked(nunused_pt.tracked_borrow_mut()), sref.avail_in as i32);
    ptr_mut_write(unused, Tracked(unused_pt.tracked_borrow_mut()), sref.next_in as *mut c_void);
}

// ---------------------------------------------------------------------------
// BZ2_bzlibVersion (bzlib.c:1363-1366)
// ---------------------------------------------------------------------------

pub exec static BZ_VERSION_BYTES: [u8; 19]
    ensures
        BZ_VERSION_BYTES[18] == 0u8,
{
    [
        b'1', b'.', b'0', b'.', b'8', b',', b' ',
        b'1', b'3', b'-', b'J', b'u', b'l', b'-',
        b'2', b'0', b'1', b'9', 0u8,
    ]
}

pub fn BZ2_bzlibVersion() -> (r: &'static [u8; 19])
    ensures
        r[18] == 0u8,
{
    &BZ_VERSION_BYTES
}

} // verus!
