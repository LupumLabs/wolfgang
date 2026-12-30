use std::fmt;

use crate::NaturalSize;

/// Nonempty dimensions, capped at 2048 per axis and 16 MiB of RGBA pixels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extent {
    width: u32,
    height: u32,
}

impl Extent {
    pub const MAX_AXIS: u32 = 2048;

    /// # Errors
    /// Rejects empty or oversized dimensions before allocation.
    pub const fn new(width: u32, height: u32) -> Result<Self, RasterError> {
        if width == 0 || height == 0 || width > Self::MAX_AXIS || height > Self::MAX_AXIS {
            return Err(RasterError::Dimensions);
        }
        Ok(Self { width, height })
    }

    #[must_use]
    pub const fn width(self) -> u32 {
        self.width
    }

    #[must_use]
    pub const fn height(self) -> u32 {
        self.height
    }

    #[must_use]
    pub const fn byte_len(self) -> usize {
        (self.width * self.height * 4) as usize
    }

    /// Validated output dimensions and mode at the trusted shader ABI.
    #[must_use]
    pub const fn shader_output(self, mode: Mode) -> [u32; 4] {
        [self.width, self.height, mode.shader_id(), 0]
    }

    /// Fits `natural` within this bound without upscaling. A source already
    /// within the bound keeps its dimensions. A larger one is reduced: its
    /// limiting axis meets the bound; the other is rounded to the nearest
    /// pixel, ties up, then clamped to at least 1. The aspect is kept only to
    /// that rounding: 12x8 into 5x4 gives 5x3.
    #[must_use]
    pub fn fit(self, natural: NaturalSize) -> Self {
        let (width, height) = (natural.width(), natural.height());
        if width <= self.width && height <= self.height {
            return Self { width, height };
        }
        if u64::from(self.width) * u64::from(height) <= u64::from(self.height) * u64::from(width) {
            Self {
                width: self.width,
                height: scale(height, self.width, width),
            }
        } else {
            Self {
                width: scale(width, self.height, height),
                height: self.height,
            }
        }
    }
}

/// `value * numerator / denominator`, rounded to nearest and at least 1. With
/// `numerator < denominator`, the result never exceeds `value`.
fn scale(value: u32, numerator: u32, denominator: u32) -> u32 {
    let doubled = 2 * u64::from(value) * u64::from(numerator) + u64::from(denominator);
    u32::try_from(doubled / (2 * u64::from(denominator))).map_or(value, |scaled| scaled.max(1))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RasterError {
    Dimensions,
    PixelLength,
    CropOutsideSource,
}

impl fmt::Display for RasterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Dimensions => "raster dimensions must be between 1 and 2048",
            Self::PixelLength => "RGBA byte count does not match raster dimensions",
            Self::CropOutsideSource => "crop must fit entirely within its source view",
        })
    }
}
impl std::error::Error for RasterError {}

/// Owned, straight-alpha RGBA8 pixels with sRGB-encoded color channels.
pub struct Raster {
    extent: Extent,
    rgba: Vec<u8>,
}

impl Raster {
    /// # Errors
    /// Rejects incomplete pixels and trailing bytes.
    pub fn new(extent: Extent, rgba: Vec<u8>) -> Result<Self, RasterError> {
        if rgba.len() != extent.byte_len() {
            return Err(RasterError::PixelLength);
        }
        Ok(Self { extent, rgba })
    }

    #[must_use]
    pub const fn extent(&self) -> Extent {
        self.extent
    }

    #[must_use]
    pub fn rgba(&self) -> &[u8] {
        &self.rgba
    }

    /// Transfers the validated pixel allocation to a host image asset.
    #[must_use]
    pub fn into_rgba(self) -> Vec<u8> {
        self.rgba
    }

    #[must_use]
    pub const fn view(&self) -> View<'_> {
        View {
            source: self,
            x: 0,
            y: 0,
            extent: self.extent,
        }
    }
}

impl fmt::Debug for Raster {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Raster")
            .field("extent", &self.extent)
            .finish_non_exhaustive()
    }
}

/// A crop cannot outlive, or be rebound to, its source pixels.
#[derive(Clone, Copy, Debug)]
pub struct View<'a> {
    pub(crate) source: &'a Raster,
    pub(crate) x: u32,
    pub(crate) y: u32,
    pub(crate) extent: Extent,
}

impl View<'_> {
    #[must_use]
    pub const fn extent(self) -> Extent {
        self.extent
    }

    /// Validated shader ABI words: output dimensions/mode, then source crop.
    #[must_use]
    pub const fn shader_uniform(self, output: Extent, mode: Mode) -> [[u32; 4]; 2] {
        [
            output.shader_output(mode),
            [self.x, self.y, self.extent.width, self.extent.height],
        ]
    }

    /// Coordinates are relative to this view, including for nested crops.
    ///
    /// # Errors
    /// Rejects crops that cross the current view's boundary, including overflow.
    pub const fn crop(self, x: u32, y: u32, extent: Extent) -> Result<Self, RasterError> {
        if x > self.extent.width
            || y > self.extent.height
            || extent.width > self.extent.width - x
            || extent.height > self.extent.height - y
        {
            return Err(RasterError::CropOutsideSource);
        }
        Ok(Self {
            source: self.source,
            x: self.x + x,
            y: self.y + y,
            extent,
        })
    }
}

/// Color space in which downscaling averages pixel values.
///
/// `Encoded` averages premultiplied encoded sRGB channels (the default,
/// matching `decode` and `Animation::render`). `Linear` decodes sRGB through
/// an exact, convex 16-bit integer table before premultiplied area averaging
/// and re-encodes to the nearest sRGB level, avoiding the darkening of
/// high-contrast detail.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Light {
    #[default]
    Encoded,
    Linear,
}

/// A closed host vocabulary, independent of guest code and GPU resource handles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Original,
    Glass,
    Engraving,
    Blueprint,
    Relief,
    Halftone,
    Prism,
    Kaleidoscope,
}

impl Mode {
    /// Cycles the finite host catalogue.
    #[must_use]
    pub const fn next(self) -> Self {
        match self {
            Self::Original => Self::Glass,
            Self::Glass => Self::Engraving,
            Self::Engraving => Self::Blueprint,
            Self::Blueprint => Self::Relief,
            Self::Relief => Self::Halftone,
            Self::Halftone => Self::Prism,
            Self::Prism => Self::Kaleidoscope,
            Self::Kaleidoscope => Self::Original,
        }
    }

    /// Reverses one catalogue step.
    #[must_use]
    pub const fn previous(self) -> Self {
        match self {
            Self::Original => Self::Kaleidoscope,
            Self::Glass => Self::Original,
            Self::Engraving => Self::Glass,
            Self::Blueprint => Self::Engraving,
            Self::Relief => Self::Blueprint,
            Self::Halftone => Self::Relief,
            Self::Prism => Self::Halftone,
            Self::Kaleidoscope => Self::Prism,
        }
    }

    pub const ALL: [Self; 8] = [
        Self::Original,
        Self::Glass,
        Self::Engraving,
        Self::Blueprint,
        Self::Relief,
        Self::Halftone,
        Self::Prism,
        Self::Kaleidoscope,
    ];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Original => "original",
            Self::Glass => "glass",
            Self::Engraving => "engraving",
            Self::Blueprint => "blueprint",
            Self::Relief => "relief",
            Self::Halftone => "halftone",
            Self::Prism => "prism",
            Self::Kaleidoscope => "kaleidoscope",
        }
    }

    pub(crate) const fn shader_id(self) -> u32 {
        match self {
            Self::Original => 0,
            Self::Glass => 1,
            Self::Engraving => 2,
            Self::Blueprint => 3,
            Self::Relief => 4,
            Self::Halftone => 5,
            Self::Prism => 6,
            Self::Kaleidoscope => 7,
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// `Extent::new` admits exactly `1..=2048` on both axes and `byte_len`
    /// never overflows or exceeds 16 MiB.
    #[kani::proof]
    fn extent_bounds_and_byte_len() {
        let w: u32 = kani::any();
        let h: u32 = kani::any();
        match Extent::new(w, h) {
            Ok(ext) => {
                assert!(w >= 1 && w <= Extent::MAX_AXIS);
                assert!(h >= 1 && h <= Extent::MAX_AXIS);
                assert_eq!(ext.width(), w);
                assert_eq!(ext.height(), h);
                assert!(ext.byte_len() >= 4);
                assert!(ext.byte_len() <= 16 * 1024 * 1024);
            }
            Err(err) => {
                assert_eq!(err, RasterError::Dimensions);
                assert!(w == 0 || h == 0 || w > Extent::MAX_AXIS || h > Extent::MAX_AXIS);
            }
        }
    }

    /// `Mode::next` and `Mode::previous` step cleanly around the 8-mode
    /// catalogue as exact inverses (no shorter cycles) with pairwise distinct
    /// shader ids in `0..8`.
    #[kani::proof]
    fn mode_cycle_invariants() {
        let len = Mode::ALL.len();
        assert_eq!(len, 8);
        let i: usize = kani::any();
        let j: usize = kani::any();
        kani::assume(i < len && j < len);
        let mode = Mode::ALL[i];
        let other = Mode::ALL[j];
        assert!(mode.shader_id() < 8);
        if i != j {
            assert_ne!(mode, other);
            assert_ne!(mode.shader_id(), other.shader_id());
        }
        let next = mode.next();
        let prev = mode.previous();
        assert_eq!(next, Mode::ALL[(i + 1) % len]);
        assert_eq!(prev, Mode::ALL[(i + len - 1) % len]);
        assert_eq!(next.previous(), mode);
        assert_eq!(prev.next(), mode);
    }

    /// For root rasters with axes in `1..=8` and arbitrary `u32` crop offsets
    /// and extents, `View::crop` admits exactly in-bounds sub-rectangles
    /// without overflow and keeps nested crops inside both parent and root.
    #[kani::proof]
    fn view_crop_stays_within_source() {
        let sw: u32 = kani::any();
        let sh: u32 = kani::any();
        kani::assume((1..=8).contains(&sw) && (1..=8).contains(&sh));
        let root_ext = Extent::new(sw, sh).unwrap();
        let raster = Raster::new(root_ext, vec![0_u8; root_ext.byte_len()]).unwrap();
        let root = raster.view();

        let x1: u32 = kani::any();
        let y1: u32 = kani::any();
        let w1: u32 = kani::any();
        let h1: u32 = kani::any();
        let Ok(e1) = Extent::new(w1, h1) else {
            return;
        };
        let fits1 = u64::from(x1) + u64::from(w1) <= u64::from(sw)
            && u64::from(y1) + u64::from(h1) <= u64::from(sh);
        let c1 = match root.crop(x1, y1, e1) {
            Ok(view) => {
                assert!(fits1);
                assert_eq!(view.x, x1);
                assert_eq!(view.y, y1);
                assert_eq!(view.extent, e1);
                view
            }
            Err(err) => {
                assert!(!fits1);
                assert_eq!(err, RasterError::CropOutsideSource);
                return;
            }
        };

        let x2: u32 = kani::any();
        let y2: u32 = kani::any();
        let w2: u32 = kani::any();
        let h2: u32 = kani::any();
        let Ok(e2) = Extent::new(w2, h2) else {
            return;
        };
        let fits2 = u64::from(x2) + u64::from(w2) <= u64::from(w1)
            && u64::from(y2) + u64::from(h2) <= u64::from(h1);
        match c1.crop(x2, y2, e2) {
            Ok(c2) => {
                assert!(fits2);
                assert_eq!(c2.x, x1 + x2);
                assert_eq!(c2.y, y1 + y2);
                assert_eq!(c2.extent, e2);
                assert!(u64::from(c2.x) + u64::from(c2.extent.width()) <= u64::from(sw));
                assert!(u64::from(c2.y) + u64::from(c2.extent.height()) <= u64::from(sh));
            }
            Err(err) => {
                assert!(!fits2);
                assert_eq!(err, RasterError::CropOutsideSource);
            }
        }
    }
}
