#![cfg(any(target_os = "linux", target_os = "macos"))]

#[path = "correction.rs"]
mod correction;

#[path = "deliberation.rs"]
mod deliberation;

#[path = "proposal.rs"]
mod proposal;

#[path = "rejection.rs"]
mod rejection;

#[path = "support.rs"]
mod support;
