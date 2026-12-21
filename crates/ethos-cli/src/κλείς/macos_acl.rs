#![allow(unsafe_code)]

use std::ffi::{c_int, c_void};
use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;
use std::ptr::{self, NonNull};

type RawAcl = *mut c_void;

// Darwin `sys/acl.h` ABI constants.
const ACL_TYPE_EXTENDED: c_int = 0x100;
const ACL_FIRST_ENTRY: c_int = 0;

unsafe extern "C" {
    fn acl_get_fd_np(fd: c_int, acl_type: c_int) -> RawAcl;
    fn acl_get_entry(acl: RawAcl, entry_id: c_int, entry: *mut *mut c_void) -> c_int;
    fn acl_free(object: *mut c_void) -> c_int;
}

struct ἈποδοτέονAcl(NonNull<c_void>);

impl Drop for ἈποδοτέονAcl {
    fn drop(&mut self) {
        // SAFETY: `acl_get_fd_np` returned this owned allocation once.
        unsafe {
            acl_free(self.0.as_ptr());
        }
    }
}

pub(super) fn ἔχει_ἐπεκτεταμένα(ἀρχεῖον: &File) -> io::Result<bool> {
    // SAFETY: the borrowed descriptor remains open through the query.
    let ὠμὸν_acl = unsafe { acl_get_fd_np(ἀρχεῖον.as_raw_fd(), ACL_TYPE_EXTENDED) };
    let Some(acl) = NonNull::new(ὠμὸν_acl) else {
        let λάθος = io::Error::last_os_error();
        return if λάθος.kind() == io::ErrorKind::NotFound {
            Ok(false)
        } else {
            Err(λάθος)
        };
    };
    let acl = ἈποδοτέονAcl(acl);
    let mut λῆμμα = ptr::null_mut();
    // SAFETY: `acl` is live and `λῆμμα` is a valid out-pointer.
    match unsafe { acl_get_entry(acl.0.as_ptr(), ACL_FIRST_ENTRY, &raw mut λῆμμα) } {
        0 => Ok(true),
        _ => Err(io::Error::last_os_error()),
    }
}
