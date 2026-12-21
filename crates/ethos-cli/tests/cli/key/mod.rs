#![cfg(any(target_os = "linux", target_os = "macos"))]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

use super::{ethos, κείμενον, ὁδὸς_ἀναγραφῆς};

#[path = "βίος.rs"]
mod βίος;

#[path = "κῦρος/mod.rs"]
mod κῦρος;
