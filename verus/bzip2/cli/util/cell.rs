// Linked-list and environment-variable flag parsing from bzip2.c (lines 1719-1799):
// Cell, myMalloc, mkCell, snocString, freeCellList, addFlagsFromEnvStr (addFlagsFromEnvVar), ISFLAG.
// All functions are fully verified with `--no-cheating`.
use crate::filename::{
    cstr_bytes, cstr_len, cstr_len_spec, cstr_slice_valid, lemma_cstr_len_props,
    lemma_cstr_len_unique, FILE_NAME_LEN, FILE_NAME_MAX,
};
use libc_io::arr::{carve, rd, uncarve, wr, Arr};
use libc_io::{c_exit, c_write_stderr_bytes, cstr_valid};
use libc_spec::{c_free, c_malloc, malloc_block};
use vstd::layout::{align_of, size_of};
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::align_of_u8};

/// C: `typedef struct zzzz { Char *name; struct zzzz *link; } Cell;` (bzip2.c:1719-1724).
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Cell {
    pub name: *mut u8,
    pub link: *mut Cell,
}

/// Spec length of a NUL-terminated `Arr<u8>`.
pub open spec fn arr_cstr_len_from(a: Arr<u8>, i: nat) -> nat
    decreases a.n - i,
{
    if i >= a.n {
        0nat
    } else if a.val(i as int) == 0u8 {
        0nat
    } else {
        1nat + arr_cstr_len_from(a, i + 1)
    }
}

pub open spec fn arr_cstr_len(a: Arr<u8>) -> nat {
    arr_cstr_len_from(a, 0)
}

pub open spec fn arr_cstr_bytes(a: Arr<u8>) -> Seq<u8> {
    Seq::new(arr_cstr_len(a), |k: int| a.val(k))
}

proof fn lemma_arr_cstr_from_props(a: Arr<u8>, i: nat, z: int)
    requires
        a.wf(),
        i <= z < a.n,
        forall|k: int| i <= k <= z ==> #[trigger] a.init(k),
        a.val(z) == 0u8,
    ensures
        i + arr_cstr_len_from(a, i) <= z,
        i + arr_cstr_len_from(a, i) < a.n,
        forall|k: int| i <= k <= i + arr_cstr_len_from(a, i) ==> #[trigger] a.init(k),
        a.val((i + arr_cstr_len_from(a, i)) as int) == 0u8,
        forall|k: int| i <= k < i + arr_cstr_len_from(a, i) ==> a.val(k) != 0u8,
    decreases a.n - i,
{
    if a.val(i as int) != 0u8 {
        assert(i < z);
        lemma_arr_cstr_from_props(a, i + 1, z);
    }
}

pub proof fn lemma_arr_cstr_props(a: Arr<u8>)
    requires
        cstr_valid(a),
    ensures
        arr_cstr_len(a) < a.n,
        forall|k: int| 0 <= k <= arr_cstr_len(a) ==> #[trigger] a.init(k),
        a.val(arr_cstr_len(a) as int) == 0u8,
        forall|k: int| 0 <= k < arr_cstr_len(a) ==> a.val(k) != 0u8,
{
    let z = choose|z: int|
        0 <= z < a.n
            && (forall|k: int| 0 <= k <= z ==> #[trigger] a.init(k))
            && a.val(z) == 0u8;
    lemma_arr_cstr_from_props(a, 0, z);
}

pub proof fn lemma_arr_cstr_len_unique(a: Arr<u8>, len: nat)
    requires
        a.wf(),
        len < a.n,
        forall|k: int| 0 <= k <= len ==> #[trigger] a.init(k),
        a.val(len as int) == 0u8,
        forall|k: int| 0 <= k < len ==> a.val(k) != 0u8,
    ensures
        cstr_valid(a),
        arr_cstr_len(a) == len,
{
    assert(0 <= len < a.n && (forall|k: int| 0 <= k <= len ==> #[trigger] a.init(k)) && a.val(len as int) == 0u8);
    lemma_arr_cstr_props(a);
    let l = arr_cstr_len(a);
    if l < len {
        assert(a.val(l as int) != 0u8);
    } else if len < l {
        assert(a.val(len as int) != 0u8);
    }
}

/// Linear ownership of a null-terminated singly-linked list of `Cell` nodes.
pub tracked struct CellListPerm {
    pub ghost ptrs: Seq<*mut Cell>,
    pub tracked cells: Map<int, PointsTo<Cell>>,
    pub tracked names: Map<int, Arr<u8>>,
}

impl CellListPerm {
    pub open spec fn wf(&self, root: *mut Cell) -> bool {
        &&& self.valid_list(root)
        &&& forall|i: int| #![trigger self.ptrs[i]] 0 <= i < self.ptrs.len() ==> {
            &&& malloc_block(self.ptrs[i] as *mut u8, size_of::<Cell>() as int)
            &&& malloc_block(self.names[i].base, self.names[i].n as int)
        }
    }

    /// Read-only traversal needs the links and initialized C strings.
    pub open spec fn valid_list(&self, root: *mut Cell) -> bool {
        let len = self.ptrs.len();
        &&& (len == 0 ==> root@.addr == 0)
        &&& (len > 0 ==> root == self.ptrs[0])
        &&& forall|i: int|
            #![trigger self.ptrs[i]]
            #![trigger self.cells[i]]
            #![trigger self.names[i]]
            0 <= i < len ==> {
                &&& self.ptrs[i]@.addr != 0
                &&& self.ptrs[i]@.metadata == ()
                &&& self.cells.dom().contains(i)
                &&& self.cells[i].ptr() == self.ptrs[i]
                &&& self.cells[i].is_init()
                &&& (i + 1 < len ==> self.cells[i].value().link == self.ptrs[i + 1])
                &&& (i + 1 == len ==> self.cells[i].value().link@.addr == 0)
                &&& self.cells[i].value().name@.addr != 0
                &&& self.names.dom().contains(i)
                &&& self.names[i].base == self.cells[i].value().name
                &&& cstr_valid(self.names[i])
            }
    }

    pub open spec fn len(&self) -> nat {
        self.ptrs.len()
    }

    pub open spec fn strings(&self) -> Seq<Seq<u8>> {
        Seq::new(self.ptrs.len(), |i: int| arr_cstr_bytes(self.names[i]))
    }

    pub proof fn empty() -> (tracked r: CellListPerm)
        ensures
            r.wf(core::ptr::null_mut()),
            r.len() == 0,
            r.strings() =~= Seq::empty(),
    {
        CellListPerm {
            ptrs: Seq::empty(),
            cells: Map::tracked_empty(),
            names: Map::tracked_empty(),
        }
    }
}

/// C: `myMalloc(Int32 n)` (bzip2.c:1728-1736).
/// Allocates `n` bytes via `c_malloc`, exiting on out-of-memory.
pub fn myMalloc(n: usize) -> (r: (*mut u8, Tracked<PointsToRaw>))
    requires
        n > 0,
        n <= isize::MAX as usize,
    ensures
        malloc_block(r.0, n as int),
        r.0@.metadata == (),
        r.0@.addr != 0,
        r.1@.is_range(r.0.addr() as int, n as int),
        r.1@.provenance() == r.0@.provenance,
        r.0.addr() + n < usize::MAX,
        r.0.addr() as int % 8 == 0,
{
    let (p, Tracked(raw)) = c_malloc(n);
    if p.addr() == 0 {
        c_write_stderr_bytes(b"\nbzip2: couldn't allocate enough memory\n");
        c_exit(1);
    }
    (p, Tracked(raw))
}

/// C: `mkCell(void)` (bzip2.c:1740-1749).
pub fn mkCell() -> (r: (*mut Cell, Tracked<PointsTo<Cell>>))
    ensures
        malloc_block(r.0 as *mut u8, size_of::<Cell>() as int),
        r.0@.addr != 0,
        r.0@.metadata == (),
        r.1@.ptr() == r.0,
        r.1@.is_init(),
        r.1@.value().name@.addr == 0,
        r.1@.value().link@.addr == 0,
{
    let sz: usize = core::mem::size_of::<Cell>();
    let al: usize = core::mem::align_of::<Cell>();
    if sz == 0 || sz > isize::MAX as usize || al != 8 {
        c_exit(3);
    }
    let (raw_p, Tracked(raw)) = myMalloc(sz);
    let p: *mut Cell = raw_p as *mut Cell;
    let tracked mut pt: PointsTo<Cell> = raw.into_typed::<Cell>(p.addr());
    ptr_mut_write(
        p,
        Tracked(&mut pt),
        Cell {
            name: core::ptr::null_mut(),
            link: core::ptr::null_mut(),
        },
    );
    (p, Tracked(pt))
}

/// Allocates `5 + strlen(name)` bytes and copies `name` into a fresh `Arr<u8>`.
fn alloc_name_arr(name: &[u8]) -> (r: (*mut u8, Tracked<Arr<u8>>))
    requires
        cstr_slice_valid(name@),
    ensures
        malloc_block(r.0, r.1@.n as int),
        r.0@.addr != 0,
        r.1@.base == r.0,
        cstr_valid(r.1@),
        arr_cstr_bytes(r.1@) =~= cstr_bytes(name@),
{
    let nlen = cstr_len(name);
    if nlen > (isize::MAX as usize) - 5 {
        c_write_stderr_bytes(b"\nbzip2: couldn't allocate enough memory\n");
        c_exit(1);
    }
    let alloc_sz: usize = nlen + 5;
    let (buf_ptr, Tracked(buf_raw)) = myMalloc(alloc_sz);
    let tracked mut arr = carve::<u8>(buf_raw, buf_ptr, alloc_sz as nat);

    let mut i: usize = 0;
    while i < nlen
        invariant
            0 <= i <= nlen,
            cstr_slice_valid(name@),
            nlen as nat == cstr_len_spec(name@),
            nlen < name.len(),
            alloc_sz == nlen + 5,
            arr.wf(),
            arr.base == buf_ptr,
            arr.n == alloc_sz as nat,
            forall|k: int| 0 <= k < nlen ==> name[k] != 0u8,
            forall|k: int| 0 <= k < i ==> #[trigger] arr.init(k) && arr.val(k) == name[k],
        decreases nlen - i,
    {
        wr(buf_ptr, i, name[i], Tracked(&mut arr));
        i = i + 1;
    }
    wr(buf_ptr, nlen, 0u8, Tracked(&mut arr));
    proof {
        lemma_arr_cstr_len_unique(arr, nlen as nat);
        assert forall|k: int| 0 <= k < nlen implies arr_cstr_bytes(arr)[k] == cstr_bytes(name@)[k] by {
            assert(arr.init(k));
        }
        assert(arr_cstr_bytes(arr) =~= cstr_bytes(name@));
    }
    (buf_ptr, Tracked(arr))
}

/// C: `snocString(Cell *root, Char *name)` (bzip2.c:1753-1767).
/// Appends a newly allocated `Cell` containing a copy of `name` to the end of the list.
pub fn snocString(
    root: *mut Cell,
    name: &[u8],
    Tracked(perm): Tracked<&mut CellListPerm>,
) -> (new_root: *mut Cell)
    requires
        old(perm).wf(root),
        cstr_slice_valid(name@),
    ensures
        final(perm).wf(new_root),
        final(perm).len() == old(perm).len() + 1,
        final(perm).strings() =~= old(perm).strings().push(cstr_bytes(name@)),
        old(perm).len() > 0 ==> new_root == root,
{
    let (cell_ptr, Tracked(mut cell_pt)) = mkCell();
    let (buf_ptr, Tracked(arr)) = alloc_name_arr(name);

    ptr_mut_write(
        cell_ptr,
        Tracked(&mut cell_pt),
        Cell {
            name: buf_ptr,
            link: core::ptr::null_mut(),
        },
    );

    if root.addr() == 0 {
        proof {
            assert(perm.len() == 0);
            perm.ptrs = perm.ptrs.push(cell_ptr);
            perm.cells.tracked_insert(0, cell_pt);
            perm.names.tracked_insert(0, arr);
        }
        cell_ptr
    } else {
        proof {
            assert(perm.len() > 0);
        }
        let mut cur: *mut Cell = root;
        let ghost mut idx: int = 0;
        loop
            invariant
                perm.wf(root),
                0 <= idx < perm.ptrs.len(),
                cur == perm.ptrs[idx],
            ensures
                idx + 1 == perm.ptrs.len(),
                cur == perm.ptrs[idx],
            decreases perm.ptrs.len() - idx,
        {
            let next: *mut Cell = {
                let c = ptr_ref(cur, Tracked(perm.cells.tracked_borrow(idx)));
                c.link
            };
            if next.addr() == 0 {
                proof {
                    assert(idx + 1 == perm.ptrs.len());
                }
                break;
            }
            proof {
                assert(idx + 1 < perm.ptrs.len());
                assert(next == perm.ptrs[idx + 1]);
                idx = idx + 1;
            }
            cur = next;
        }
        let last_name: *mut u8 = {
            let c = ptr_ref(cur, Tracked(perm.cells.tracked_borrow(idx)));
            c.name
        };
        ptr_mut_write(
            cur,
            Tracked(perm.cells.tracked_borrow_mut(idx)),
            Cell {
                name: last_name,
                link: cell_ptr,
            },
        );
        proof {
            let new_idx: int = perm.ptrs.len() as int;
            assert(idx == new_idx - 1);
            perm.ptrs = perm.ptrs.push(cell_ptr);
            perm.cells.tracked_insert(new_idx, cell_pt);
            perm.names.tracked_insert(new_idx, arr);
            assert(perm.wf(root)) by {
                assert forall|i: int| 0 <= i < perm.ptrs.len() implies {
                    &&& perm.ptrs[i]@.addr != 0
                    &&& perm.ptrs[i]@.metadata == ()
                    &&& perm.cells.dom().contains(i)
                    &&& perm.cells[i].ptr() == perm.ptrs[i]
                    &&& perm.cells[i].is_init()
                    &&& (i + 1 < perm.ptrs.len() ==> perm.cells[i].value().link == perm.ptrs[i + 1])
                    &&& (i + 1 == perm.ptrs.len() ==> perm.cells[i].value().link@.addr == 0)
                    &&& perm.cells[i].value().name@.addr != 0
                    &&& perm.names.dom().contains(i)
                    &&& perm.names[i].base == perm.cells[i].value().name
                    &&& cstr_valid(perm.names[i])
                    &&& malloc_block(perm.ptrs[i] as *mut u8, size_of::<Cell>() as int)
                    &&& malloc_block(perm.names[i].base, perm.names[i].n as int)
                } by {
                    if i < idx {
                        assert(perm.ptrs[i] == old(perm).ptrs[i]);
                        assert(perm.cells[i] == old(perm).cells[i]);
                        assert(perm.names[i] == old(perm).names[i]);
                    } else if i == idx {
                        assert(perm.ptrs[i] == cur);
                        assert(perm.cells[i].value().link == cell_ptr);
                        assert(perm.ptrs[i + 1] == cell_ptr);
                        assert(perm.names[i] == old(perm).names[i]);
                    } else {
                        assert(i == new_idx);
                    }
                };
            };
        }
        root
    }
}

/// Frees all nodes and their `name` strings in a `Cell` linked list (bzip2.c:2051-2057).
pub fn freeCellList(root: *mut Cell, Tracked(perm): Tracked<CellListPerm>)
    requires
        perm.wf(root),
{
    let tracked mut perm = perm;
    let mut cur: *mut Cell = root;
    let ghost mut idx: int = 0;
    let ghost total: int = perm.ptrs.len() as int;
    while cur.addr() != 0
        invariant
            0 <= idx <= total,
            total == perm.ptrs.len(),
            idx == total ==> cur@.addr == 0,
            idx < total ==> cur == perm.ptrs[idx],
            forall|i: int|
                #![trigger perm.ptrs[i]]
                #![trigger perm.cells[i]]
                #![trigger perm.names[i]]
                idx <= i < total ==> {
                    &&& perm.ptrs[i]@.addr != 0
                    &&& perm.ptrs[i]@.metadata == ()
                    &&& perm.cells.dom().contains(i)
                    &&& perm.cells[i].ptr() == perm.ptrs[i]
                    &&& perm.cells[i].is_init()
                    &&& (i + 1 < total ==> perm.cells[i].value().link == perm.ptrs[i + 1])
                    &&& (i + 1 == total ==> perm.cells[i].value().link@.addr == 0)
                    &&& perm.cells[i].value().name@.addr != 0
                    &&& perm.names.dom().contains(i)
                    &&& perm.names[i].base == perm.cells[i].value().name
                    &&& cstr_valid(perm.names[i])
                    &&& malloc_block(perm.ptrs[i] as *mut u8, size_of::<Cell>() as int)
                    &&& malloc_block(perm.names[i].base, perm.names[i].n as int)
                },
        decreases total - idx,
    {
        let tracked mut cell_pt = perm.cells.tracked_remove(idx);
        let tracked name_arr = perm.names.tracked_remove(idx);
        let c: Cell = ptr_mut_read(cur, Tracked(&mut cell_pt));
        let next = c.link;
        let name_ptr = c.name;
        let tracked name_raw = uncarve(name_arr);
        c_free(name_ptr, Tracked(name_raw));
        let tracked cell_raw = cell_pt.into_raw();
        c_free(cur as *mut u8, Tracked(cell_raw));
        cur = next;
        proof {
            idx = idx + 1;
        }
    }
}

/// C-locale `isspace((unsigned char)c)`: `' '`, `'\t'`, `'\n'`, `'\v'`, `'\f'`, `'\r'`.
pub open spec fn is_ascii_c_space_spec(c: u8) -> bool {
    c == 0x20u8 || (0x09u8 <= c && c <= 0x0Du8)
}

pub fn is_ascii_c_space(c: u8) -> (r: bool)
    ensures
        r == is_ascii_c_space_spec(c),
{
    c == 0x20u8 || (0x09u8 <= c && c <= 0x0Du8)
}

/// Core of `addFlagsFromEnvVar(Cell** argList, Char* varName)` (bzip2.c:1771-1799).
/// Splits `env_str` on ASCII whitespace into tokens of at most `FILE_NAME_MAX` (1024) bytes,
/// appending each token via `snocString`.
pub fn addFlagsFromEnvStr(
    argList: *mut Cell,
    env_str: &[u8],
    Tracked(perm): Tracked<&mut CellListPerm>,
) -> (new_root: *mut Cell)
    requires
        old(perm).wf(argList),
        cstr_slice_valid(env_str@),
    ensures
        final(perm).wf(new_root),
        final(perm).len() >= old(perm).len(),
{
    proof {
        lemma_cstr_len_props(env_str@);
    }
    let ghost z: nat = cstr_len_spec(env_str@);
    let mut root: *mut Cell = argList;
    let mut tmpName: [u8; FILE_NAME_LEN] = [0u8; FILE_NAME_LEN];
    let mut pos: usize = 0;
    let mut i: usize = 0;

    loop
        invariant
            perm.wf(root),
            perm.len() >= old(perm).len(),
            z < env_str.len(),
            env_str[z as int] == 0u8,
            forall|k: int| 0 <= k < z ==> env_str[k] != 0u8,
            pos + i <= z,
        decreases z - (pos + i),
    {
        if env_str[pos + i] == 0u8 {
            break;
        }
        let ghost prev_end = pos + i;
        pos = pos + i;
        i = 0;

        while is_ascii_c_space(env_str[pos])
            invariant
                pos <= z,
                z < env_str.len(),
                env_str[z as int] == 0u8,
                prev_end <= pos,
            decreases z - pos,
        {
            pos = pos + 1;
        }

        while env_str[pos + i] != 0u8 && !is_ascii_c_space(env_str[pos + i])
            invariant
                pos + i <= z,
                z < env_str.len(),
                env_str[z as int] == 0u8,
                prev_end <= pos,
                pos < z ==> !is_ascii_c_space_spec(env_str[pos as int]),
                (pos < z && i == 0) ==> env_str[pos as int] != 0u8,
            decreases z - (pos + i),
        {
            i = i + 1;
        }

        proof {
            // Either pos == z (so pos + i == z > prev_end because env_str[prev_end] != 0)
            // or pos < z and i >= 1 (so pos + i >= prev_end + 1 > prev_end).
            assert(pos + i > prev_end);
        }

        if i > 0 {
            let k: usize = if i > FILE_NAME_MAX {
                FILE_NAME_MAX
            } else {
                i
            };
            let mut j: usize = 0;
            while j < k
                invariant
                    0 <= j <= k <= FILE_NAME_MAX,
                    k <= i,
                    pos + i <= z,
                    z < env_str.len(),
                    forall|m: int| 0 <= m < z ==> env_str[m] != 0u8,
                    forall|m: int| 0 <= m < j ==> tmpName[m] == env_str[pos + m] && tmpName[m] != 0u8,
                decreases k - j,
            {
                tmpName[j] = env_str[pos + j];
                j = j + 1;
            }
            tmpName[k] = 0u8;
            proof {
                lemma_cstr_len_unique(tmpName@, k as nat);
            }
            root = snocString(root, &tmpName, Tracked(perm));
        }
    }

    root
}

/// Length of a NUL-terminated `Arr<u8>` string (used by flag parsing).
pub fn arr_strlen(p: *mut u8, Tracked(a): Tracked<&Arr<u8>>) -> (len: usize)
    requires
        cstr_valid(*a),
        a.base == p,
    ensures
        len as nat == arr_cstr_len(*a),
        len < a.n,
        a.init(len as int),
        a.val(len as int) == 0u8,
        forall|k: int| 0 <= k < len ==> #[trigger] a.init(k) && a.val(k) != 0u8,
{
    proof {
        lemma_arr_cstr_props(*a);
    }
    let ghost target = arr_cstr_len(*a);
    let mut i: usize = 0;
    loop
        invariant
            0 <= i <= target,
            target == arr_cstr_len(*a),
            target < a.n,
            a.wf(),
            a.base == p,
            forall|k: int| 0 <= k <= target ==> #[trigger] a.init(k),
            a.val(target as int) == 0u8,
            forall|k: int| 0 <= k < target ==> a.val(k) != 0u8,
        ensures
            i as nat == target,
        decreases target - i,
    {
        if rd(p, i, Tracked(a)) == 0u8 {
            break;
        }
        i = i + 1;
    }
    i
}

/// Verified `ISFLAG(s)` (`strcmp(aa->name, s) == 0`) on a `Cell`'s `name` `Arr<u8>` (bzip2.c:1803).
pub fn is_flag(name_ptr: *mut u8, flag: &[u8], Tracked(a): Tracked<&Arr<u8>>) -> (eq: bool)
    requires
        cstr_valid(*a),
        a.base == name_ptr,
        cstr_slice_valid(flag@),
    ensures
        eq <==> (arr_cstr_bytes(*a) =~= cstr_bytes(flag@)),
{
    proof {
        lemma_arr_cstr_props(*a);
        lemma_cstr_len_props(flag@);
    }
    let ghost la = arr_cstr_len(*a);
    let ghost lb = cstr_len_spec(flag@);
    let mut i: usize = 0;
    loop
        invariant
            0 <= i <= la,
            0 <= i <= lb,
            la == arr_cstr_len(*a),
            lb == cstr_len_spec(flag@),
            la < a.n,
            lb < flag.len(),
            a.wf(),
            a.base == name_ptr,
            forall|k: int| 0 <= k <= la ==> #[trigger] a.init(k),
            a.val(la as int) == 0u8,
            forall|k: int| 0 <= k < la ==> a.val(k) != 0u8,
            flag[lb as int] == 0u8,
            forall|k: int| 0 <= k < lb ==> flag[k] != 0u8,
            forall|k: int| 0 <= k < i ==> a.val(k) == flag[k] && a.val(k) != 0u8,
        decreases flag.len() - i,
    {
        let ca = rd(name_ptr, i, Tracked(a));
        let cb = flag[i];
        if ca != cb {
            proof {
                if arr_cstr_bytes(*a) =~= cstr_bytes(flag@) {
                    assert(arr_cstr_bytes(*a).len() == cstr_bytes(flag@).len());
                    assert(la == lb);
                    if i < la {
                        assert(arr_cstr_bytes(*a)[i as int] == cstr_bytes(flag@)[i as int]);
                    }
                }
            }
            return false;
        }
        if ca == 0u8 {
            proof {
                assert(i == la && i == lb);
            }
            return true;
        }
        i = i + 1;
    }
}

/// Verified `strncmp(aa->name, prefix, strlen(prefix)) == 0` on a `Cell`'s `name` `Arr<u8>`.
pub fn arr_starts_with(name_ptr: *mut u8, prefix: &[u8], Tracked(a): Tracked<&Arr<u8>>) -> (r: bool)
    requires
        cstr_valid(*a),
        a.base == name_ptr,
        cstr_slice_valid(prefix@),
    ensures
        r <==> (arr_cstr_len(*a) >= cstr_len_spec(prefix@)
            && forall|k: int| 0 <= k < cstr_len_spec(prefix@) ==> a.val(k) == prefix[k]),
{
    proof {
        lemma_arr_cstr_props(*a);
        lemma_cstr_len_props(prefix@);
    }
    let ns = arr_strlen(name_ptr, Tracked(a));
    let np = cstr_len(prefix);
    if ns < np {
        return false;
    }
    let mut i: usize = 0;
    while i < np
        invariant
            0 <= i <= np <= ns,
            ns as nat == arr_cstr_len(*a),
            np as nat == cstr_len_spec(prefix@),
            ns < a.n,
            np < prefix.len(),
            a.wf(),
            a.base == name_ptr,
            forall|k: int| 0 <= k <= ns ==> #[trigger] a.init(k),
            forall|k: int| 0 <= k < i ==> a.val(k) == prefix[k],
        decreases np - i,
    {
        if rd(name_ptr, i, Tracked(a)) != prefix[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

} // verus!
