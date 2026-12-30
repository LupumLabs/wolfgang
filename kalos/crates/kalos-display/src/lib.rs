//! Host-owned raster presentation. No paths, guest shaders, clocks, or scheduling.
//!
//! Timed media answers to the host's elapsed time: `Timeline` selects the frame
//! due and when the next one is, exactly, without reading a clock.
//!
//! A `View` borrows its validated source; every crop stays within that source.
//! The optional GPU adapter executes only the embedded, finite shader catalogue.

pub mod alma;
mod medium;
mod model;
mod mp4;
mod timed;
pub use medium::{
    Cancel, Format, MAX_ENCODED_BYTES, Medium, NaturalSize, Page, Pages, Refusal, Source,
};
pub use model::{Extent, Light, Mode, Raster, RasterError, View};
pub use mp4::{
    FourCc, MAX_COMPATIBLE_BRANDS, MAX_MP4_BOXES, MAX_MP4_DEPTH, MAX_MP4_TRACKS, Mp4BoxSummary,
    Mp4Summary, Mp4TrackKind, Mp4TrackSummary, inspect_mp4,
};
pub use timed::{Cue, Repeat, TimeBase, Timeline};

#[cfg(any(feature = "gif", feature = "apng"))]
mod animation;
#[cfg(feature = "apng")]
mod apng;
#[cfg(feature = "decode")]
mod decode;
#[cfg(feature = "gif")]
mod gif;
#[cfg(feature = "decode")]
mod jpeg;
#[cfg(any(feature = "decode", feature = "gif", feature = "apng"))]
mod resample;
#[cfg(any(feature = "gif", feature = "apng"))]
pub use animation::Animation;
#[cfg(feature = "decode")]
pub use decode::{Fitted, decode, decode_exact, decode_with_light, measure};

#[cfg(feature = "gpu")]
mod gpu;
#[cfg(feature = "gpu")]
pub use gpu::{GpuError, Renderer};

/// Trusted shader source for host adapters. It is never supplied by a guest.
pub const SHADER: &str = concat!(
    include_str!("shaders/settings.wgsl"),
    include_str!("shaders/compute-bindings.wgsl"),
    include_str!("shaders/filters.wgsl"),
    include_str!("shaders/compute.wgsl"),
);

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
mod readme_doctests {}
