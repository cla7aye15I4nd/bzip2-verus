// Verification-only clients. Never compile or run the invalid examples.
#![allow(unused)]
use bzlib_sys::{call_bzalloc, call_bzfree, BzStream};
use libc_io::{c_fclose, c_stdout, FdPerm, FilePerm};
use libc_spec::{c_free, c_malloc};
use vstd::prelude::*;

verus! {

fn valid(strm: &BzStream) {
    let (p, Tracked(raw)) = c_malloc(8);
    if p.addr() != 0 {
        c_free(p, Tracked(raw));
    }
    let (q, Tracked(raw)) = call_bzalloc(strm, 8);
    if q.addr() != 0 {
        call_bzfree(strm, q, Tracked(raw));
    }
}

#[cfg(wrong_free)]
fn wrong_free() {
    let (p, Tracked(pp)) = c_malloc(8);
    let (q, Tracked(qq)) = c_malloc(8);
    if p.addr() != 0 && q.addr() != 0 {
        c_free(p, Tracked(pp));
        c_free(p, Tracked(qq));
    }
}

#[cfg(wrong_bzfree)]
fn wrong_bzfree(strm: &BzStream) {
    let (p, Tracked(pp)) = call_bzalloc(strm, 8);
    let (q, Tracked(qq)) = call_bzalloc(strm, 8);
    if p.addr() != 0 && q.addr() != 0 {
        call_bzfree(strm, p, Tracked(qq));
    }
}

#[cfg(partial_free)]
fn partial_free() {
    let (p, Tracked(raw)) = c_malloc(8);
    if p.addr() != 0 {
        let tracked (prefix, rest) = raw.split(Set::range(p.addr() as int, p.addr() + 4));
        c_free(p, Tracked(prefix));
    }
}

#[cfg(wrong_allocator)]
fn wrong_allocator(strm: &BzStream) {
    let (p, Tracked(raw)) = call_bzalloc(strm, 8);
    if p.addr() != 0 {
        c_free(p, Tracked(raw));
    }
}

#[cfg(close_std)]
fn close_std() {
    let (f, Tracked(fp)) = c_stdout();
    let _ = c_fclose(f, Tracked(fp));
}

#[cfg(forge_file)]
fn forge_file() {
    let (f, _) = c_stdout();
    let tracked fake = FilePerm { ptr: f, is_std: false };
    let _ = c_fclose(f, Tracked(fake));
}

#[cfg(forge_fd)]
fn forge_fd() {
    let tracked fake = FdPerm { fd: 1 };
    let _ = libc_io::c_close(1, Tracked(fake));
}

}
