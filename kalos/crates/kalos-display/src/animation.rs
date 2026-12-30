//! Animated stills composited on demand, frame by frame, for a host clock.
//!
//! The host asks for any frame of the timeline; the result equals playing
//! every frame from the first. Seeking replays from the latest frame whose
//! composite cannot depend on earlier ones, so its cost is bounded by the
//! source's own structure, as a video's is by its group of pictures.

use std::fmt;
#[cfg(feature = "gif")]
use std::num::NonZeroU32;

#[cfg(feature = "apng")]
use crate::apng;
use crate::{
    Cancel, Cue, Extent, Format, Light, NaturalSize, Raster, Refusal, Source, Timeline,
    resample::{self, Buffers, Layout},
};
#[cfg(feature = "gif")]
use crate::{Repeat, TimeBase, gif};

/// What a frame leaves behind in its rectangle before the next is drawn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disposal {
    Keep,
    /// To transparent, not the background colour, as browsers do.
    Clear,
    /// To the canvas as it was before the frame was drawn.
    Restore,
}

/// A frame rectangle in canvas pixels, possibly beyond the canvas.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rect {
    pub left: u32,
    pub top: u32,
    pub width: u32,
    pub height: u32,
}

impl Rect {
    /// The part within `screen`, as `(left, top, width, height)`.
    pub fn clip(self, screen: NaturalSize) -> Self {
        let left = self.left.min(screen.width());
        let top = self.top.min(screen.height());
        Self {
            left,
            top,
            width: self.width.min(screen.width() - left),
            height: self.height.min(screen.height() - top),
        }
    }

    /// Pixels, at most 2^32.
    pub fn area(self) -> u64 {
        u64::from(self.width) * u64::from(self.height)
    }
}

/// Where a canvas may be nonzero: per row, a column range outside which it
/// is transparent, and a range of rows outside which every row is. Fixed in
/// size; clearing visits only painted rows' range and zeroes only within each
/// row's hull, though gaps inside a hull are zeroed again.
#[derive(Debug, Default)]
pub struct Dirty {
    /// `start..end` per row; empty when `start >= end`.
    hulls: Vec<(u32, u32)>,
    /// Rows `top..bottom` that may be nonzero.
    rows: (u32, u32),
    /// Test-only: pixels zeroed and rows visited so far.
    #[cfg(test)]
    pub written: u64,
    #[cfg(test)]
    pub visited: u64,
}

impl Dirty {
    /// A transparent canvas `height` rows tall: eight bytes a row.
    pub fn new(height: u32) -> Self {
        Self {
            hulls: vec![(0, 0); height as usize],
            ..Self::default()
        }
    }

    /// Records that `from..to` of row `y` may be nonzero.
    pub fn mark(&mut self, y: u32, from: u32, to: u32) {
        let Some(hull) = self.hulls.get_mut(y as usize).filter(|_| from < to) else {
            return;
        };
        *hull = if hull.0 >= hull.1 {
            (from, to)
        } else {
            (hull.0.min(from), hull.1.max(to))
        };
        self.rows = if self.rows.0 >= self.rows.1 {
            (y, y + 1)
        } else {
            (self.rows.0.min(y), self.rows.1.max(y + 1))
        };
    }

    fn clear_row_hull(&mut self, y: u32) {
        if let Some(hull) = self.hulls.get_mut(y as usize) {
            *hull = (0, 0);
        }
    }

    const fn set_rows(&mut self, rows: (u32, u32)) {
        self.rows = rows;
    }

    /// Zeroes whatever may be nonzero within `clip` of a canvas of `width`
    /// pixels a row, polling with the work of each row before visiting it:
    /// one, plus the pixels it zeroes. Rows visited stay done, so a clear cut
    /// short is finished by running it again.
    ///
    /// # Errors
    /// Only what `poll` returns.
    pub fn clear(
        &mut self,
        canvas: &mut [u8],
        width: u32,
        clip: Rect,
        mut poll: impl FnMut(u64) -> Result<(), Refusal>,
    ) -> Result<(), Refusal> {
        let (left, right) = (clip.left, clip.left + clip.width);
        let top = clip.top.max(self.rows.0);
        let bottom = (clip.top + clip.height).min(self.rows.1);
        if left >= right {
            return Ok(());
        }
        // Every row visited is charged; the painted range only grows, so no
        // uncharged scan ever narrows it.
        for y in top..bottom {
            let (start, end) = self.hulls[y as usize];
            let (from, to) = (start.max(left), end.min(right));
            poll(1 + u64::from(to.saturating_sub(from)))?;
            #[cfg(test)]
            {
                self.visited += 1;
            }
            if from >= to {
                continue;
            }
            let line = y as usize * width as usize;
            canvas[4 * (line + from as usize)..4 * (line + to as usize)].fill(0);
            #[cfg(test)]
            {
                self.written += u64::from(to - from);
            }
            // What is left of the hull, kept whole if the clear was inside it.
            self.hulls[y as usize] = match (from <= start, to >= end) {
                (true, true) => (0, 0),
                (true, false) => (to, end),
                (false, true) => (start, from),
                (false, false) => (start, end),
            };
        }
        Ok(())
    }
}

/// Canvas, largest restore area, and all checkpoints combined.
const MAX_COMPOSITE_ALLOC: u64 = 64 * 1024 * 1024;

/// Maximum canvas checkpoints held within `MAX_COMPOSITE_ALLOC`.
const MAX_CHECKPOINTS: usize = 16;

/// Minimum non-restoring frames of replay between anchors before taking a
/// checkpoint.
const MIN_CHECKPOINT_STRIDE: u32 = 8;

/// Minimum replay work (as a multiple of one canvas copy) before taking a
/// checkpoint, so cheap/empty frames never pay more for caching than replay.
const CHECKPOINT_WORK_FACTOR: u64 = 4;

/// Work one render may spend beyond decoding: a unit per row or pixel a
/// save, restore, or clear visits, and per frame a search inspects. Every
/// single step costs far less, so each render makes progress.
const MAX_WORK: u64 = 1 << 30;

/// Browsers show a declared GIF delay of at most 10 ms for 100 ms.
#[cfg(feature = "gif")]
const FASTEST_DELAY: u16 = 1;
#[cfg(feature = "gif")]
const SLOWED_DELAY: NonZeroU32 = NonZeroU32::new(10).unwrap();

/// What drawing or headers have shown about a frame covering the canvas
/// without depending on earlier frames. Decoding is deterministic, so an
/// answer holds for every later draw.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cover {
    Untested,
    Covers,
    Partial,
}

/// What the canvas holds. Every step that changes the canvas either is
/// idempotent over a prefix of itself or tracks completed rows in `Part`, so
/// a step cut short by cancellation or exhaustion is finished by running it
/// again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Held {
    Nothing,
    /// Frame `n`'s composite.
    Frame(u32),
    /// Frame `n`'s composite with its disposal partly applied; finishing the
    /// disposal gives the state beneath frame `n + 1`.
    Disposing(u32),
    /// The state beneath frame `n`: every earlier frame drawn and disposed,
    /// or, for a frame known to cover, anything, since it overwrites it all.
    Beneath(u32),
    /// Copying the checkpoint for `frame` into `canvas`; `rows` rows are
    /// already applied. Finishing yields `Held::Beneath(frame)`.
    Loading {
        frame: u32,
        rows: u32,
    },
    /// The state beneath `frame` plus a prefix of its paint, its save taken;
    /// `rows` rows are already applied (`0` for idempotent GIF paint) with
    /// `covered` pixels counted.
    Part {
        frame: u32,
        rows: u32,
        covered: u64,
    },
}

/// A saved canvas holding the exact state beneath `frame` (`Held::Beneath(frame)`),
/// self-contained without any restore buffer, within `MAX_COMPOSITE_ALLOC`.
struct Checkpoint {
    frame: u32,
    /// Nearest known independent frame at or before `frame` when captured.
    anchor: u32,
    /// Cumulative deterministic replay work from `anchor` up to `frame`.
    work_from_anchor: u64,
    pixels: Box<[u8]>,
    dirty_rows: (u32, u32),
}

enum Backend {
    #[cfg(feature = "gif")]
    Gif {
        index: gif::Index,
        lzw: Box<gif::Lzw>,
    },
    #[cfg(feature = "apng")]
    Apng {
        index: apng::Index,
        scratch: apng::Scratch,
    },
}

impl Backend {
    const fn screen(&self) -> NaturalSize {
        match self {
            #[cfg(feature = "gif")]
            Self::Gif { index, .. } => index.screen,
            #[cfg(feature = "apng")]
            Self::Apng { index, .. } => index.screen,
        }
    }

    fn rect(&self, frame: u32) -> Rect {
        match self {
            #[cfg(feature = "gif")]
            Self::Gif { index, .. } => index.layers[frame as usize].rect,
            #[cfg(feature = "apng")]
            Self::Apng { index, .. } => index.frames[frame as usize].rect,
        }
    }

    fn disposal(&self, frame: u32) -> Disposal {
        match self {
            #[cfg(feature = "gif")]
            Self::Gif { index, .. } => index.layers[frame as usize].disposal,
            #[cfg(feature = "apng")]
            Self::Apng { index, .. } => index.frames[frame as usize].disposal,
        }
    }

    fn max_restoring_area(&self) -> u64 {
        let screen = self.screen();
        match self {
            #[cfg(feature = "gif")]
            Self::Gif { index, .. } => index
                .layers
                .iter()
                .filter(|layer| layer.disposal == Disposal::Restore)
                .map(|layer| layer.rect.clip(screen).area())
                .max()
                .unwrap_or(0),
            #[cfg(feature = "apng")]
            Self::Apng { index, .. } => index
                .frames
                .iter()
                .filter(|frame| frame.disposal == Disposal::Restore)
                .map(|frame| frame.rect.clip(screen).area())
                .max()
                .unwrap_or(0),
        }
    }

    fn initial_covers(&self) -> Vec<Cover> {
        let screen = self.screen();
        match self {
            #[cfg(feature = "gif")]
            Self::Gif { index, .. } => index
                .layers
                .iter()
                .map(|layer| {
                    if whole(layer.rect, screen)
                        && layer.transparent.is_none()
                        && layer.disposal != Disposal::Restore
                    {
                        Cover::Untested
                    } else {
                        Cover::Partial
                    }
                })
                .collect(),
            #[cfg(feature = "apng")]
            Self::Apng { index, .. } => index
                .frames
                .iter()
                .map(|frame| {
                    if !whole(frame.rect, screen) || frame.disposal == Disposal::Restore {
                        Cover::Partial
                    } else if frame.blend == apng::Blend::Source || !index.has_alpha {
                        Cover::Covers
                    } else {
                        Cover::Untested
                    }
                })
                .collect(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn paint(
        &mut self,
        bytes: &[u8],
        frame: u32,
        canvas: &mut [u8],
        dirty: &mut Dirty,
        rows: &mut u32,
        covered: &mut u64,
        fuel: &mut u64,
        cancel: Cancel<'_>,
    ) -> Result<(bool, u64), Refusal> {
        match self {
            #[cfg(feature = "gif")]
            Self::Gif { index, lzw } => {
                let _ = (rows, covered, fuel);
                let screen = index.screen;
                let layer = &index.layers[frame as usize];
                let palette = bytes.get(layer.palette.clone()).unwrap_or_default();
                let data = bytes.get(layer.data.clone()).unwrap_or_default();
                let mut paint = gif::Paint::new(canvas, dirty, screen, layer, palette, frame == 0);
                let emitted = lzw.decode(
                    data,
                    layer.min_code,
                    layer.visible(screen),
                    |values| paint.run(values, || cancel.check()),
                    || cancel.check(),
                )?;
                Ok((
                    paint.covered == u64::from(screen.width()) * u64::from(screen.height()),
                    emitted,
                ))
            }
            #[cfg(feature = "apng")]
            Self::Apng { index, scratch } => {
                let is_covered = apng::paint(
                    bytes, index, frame, canvas, dirty, scratch, rows, covered, fuel, cancel,
                )?;
                let rect = index.frames[frame as usize].rect;
                let work = u64::from(rect.height) * (1 + u64::from(rect.width));
                Ok((is_covered, work))
            }
        }
    }
}

/// Computes how many full-canvas checkpoints fit within `MAX_COMPOSITE_ALLOC`
/// alongside the canvas and largest restoring buffer (`None` when the base
/// allocation itself exceeds the 64 MiB cap).
const fn checkpoint_slot_limit(canvas_pixels: u64, restoring_pixels: u64) -> Option<usize> {
    let Some(base_pixels) = canvas_pixels.checked_add(restoring_pixels) else {
        return None;
    };
    let Some(base_alloc) = base_pixels.checked_mul(4) else {
        return None;
    };
    if canvas_pixels == 0 || base_alloc > MAX_COMPOSITE_ALLOC {
        return None;
    }
    let frame_bytes = 4 * canvas_pixels;
    let slots = (MAX_COMPOSITE_ALLOC - base_alloc) / frame_bytes;
    let cap = MAX_CHECKPOINTS as u64;
    let bounded = if slots < cap { slots } else { cap };
    // `bounded <= MAX_CHECKPOINTS == 16`, so the low byte holds the exact value.
    Some(bounded.to_le_bytes()[0] as usize)
}

/// Pure eviction selector for [`Animation::eviction_target`]. Each entry is
/// `(frame, anchor, work_from_anchor)` in ascending `frame` order.
fn select_eviction_victim(
    entries: &[(u32, u32, u64)],
    frame: u32,
    anchor: u32,
    work_from_anchor: u64,
    replay_work: u64,
    pos: usize,
) -> Option<usize> {
    if entries.is_empty() {
        return None;
    }
    let right_gap = entries
        .get(pos)
        .filter(|&&(_, cp_anchor, _)| cp_anchor == anchor)
        .map_or(u64::MAX, |&(_, _, cp_work)| {
            cp_work.saturating_sub(work_from_anchor)
        });
    let gain = replay_work.min(right_gap);
    if entries.len() == 1 {
        let (cp_frame, _, cp_work) = entries[0];
        return (frame > cp_frame && cp_work <= gain).then_some(0);
    }
    let mut best: Option<(usize, u64)> = None;
    for (i, &(cp_frame, cp_anchor, cp_work)) in entries.iter().enumerate() {
        // Immediate predecessor of `cp` in the post-insertion schedule
        // `(entries \ {cp}) U {cand}`.
        let prev = if frame < cp_frame && (i == 0 || entries[i - 1].0 < frame) {
            if anchor == cp_anchor {
                work_from_anchor
            } else {
                0
            }
        } else if i > 0 && entries[i - 1].1 == cp_anchor {
            entries[i - 1].2
        } else {
            0
        };
        // Immediate successor of `cp` in the post-insertion schedule.
        let after = if cp_frame < frame && (i + 1 == entries.len() || frame < entries[i + 1].0) {
            Some((anchor, work_from_anchor))
        } else {
            entries
                .get(i + 1)
                .map(|&(_, after_anchor, after_work)| (after_anchor, after_work))
        };
        let next = match after {
            Some((after_anchor, after_work)) if after_anchor == cp_anchor => after_work,
            Some(_) => cp_work.saturating_add(cp_work.saturating_sub(prev)),
            None => u64::MAX,
        };
        let merged = next.saturating_sub(prev);
        if best.is_none_or(|(_, best_gap)| merged < best_gap) {
            best = Some((i, merged));
        }
    }
    best.filter(|&(_, merged)| merged <= gain).map(|(i, _)| i)
}

const fn whole(rect: Rect, screen: NaturalSize) -> bool {
    rect.left == 0
        && rect.top == 0
        && rect.width >= screen.width()
        && rect.height >= screen.height()
}

#[cfg(feature = "gif")]
fn gif_timeline(index: &gif::Index) -> Result<Timeline, Refusal> {
    let durations =
        index
            .layers
            .iter()
            .map(|layer| match NonZeroU32::new(u32::from(layer.delay)) {
                Some(delay) if layer.delay > FASTEST_DELAY => delay,
                _ => SLOWED_DELAY,
            });
    let repeat = match index.loops {
        None => Repeat::Plays(NonZeroU32::MIN),
        Some(0) => Repeat::Forever,
        Some(loops) => Repeat::Plays(NonZeroU32::MIN.saturating_add(u32::from(loops))),
    };
    Timeline::new(TimeBase::CENTISECONDS, durations, repeat)
}

/// An animated still that owns a copy of its source and one canvas.
///
/// Holds no clock, thread, or callback: the host moves it to a worker for
/// each `render` and keeps it between frames.
pub struct Animation {
    bytes: Box<[u8]>,
    backend: Backend,
    timeline: Timeline,
    /// Straight-alpha RGBA8 at the natural size; empty until first rendered.
    canvas: Vec<u8>,
    /// What a restoring frame covered before it was drawn.
    saved: Vec<u8>,
    /// Bounded canvas checkpoints (`Held::Beneath(frame)`), sorted by `frame`.
    checkpoints: Vec<Checkpoint>,
    /// Maximum checkpoints that fit alongside `canvas` and `saved` inside 64 MiB.
    max_checkpoints: usize,
    /// Non-restoring frames drawn since the last independent frame or checkpoint.
    replay_draws: u32,
    /// Deterministic replay work accumulated since the last anchor or checkpoint.
    replay_work: u64,
    /// Deterministic replay work accumulated since `anchor`.
    work_from_anchor: u64,
    /// Latest known independent frame at or before the current held state.
    anchor: u32,
    /// Where the canvas may be nonzero, so clearing skips what was never
    /// painted.
    dirty: Dirty,
    /// Reusable downscaling row accumulators (at most 64 KiB).
    sums: Vec<[u64; 4]>,
    /// Work left in this render.
    fuel: u64,
    #[cfg(test)]
    budget: u64,
    held: Held,
    /// What headers or drawing have shown about each frame covering the canvas.
    cover: Vec<Cover>,
    #[cfg(test)]
    work: Work,
}

/// Test-only accounting of what composition costs.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Work {
    draws: u32,
    inspections: u64,
    clears: u32,
    saved_rows: u64,
    checkpoints_saved: u32,
    checkpoints_loaded: u32,
}

impl Animation {
    /// Walks the structure and bounds memory without decoding pixels.
    ///
    /// Accepts `Format::Gif` under `gif` and `Format::Png` with an `acTL`
    /// chunk before `IDAT` under `apng`; a plain still PNG refuses as
    /// `Unsupported` without copying the input.
    ///
    /// # Errors
    /// Refuses unsupported formats or non-animated PNGs as `Unsupported`;
    /// malformed headers, frames, or empty dimensions as `Invalid`; dimensions
    /// beyond `NaturalSize::MAX_PIXELS` (or 16384 per axis for APNG) as
    /// `Dimensions`; more than `Timeline::MAX_FRAMES` frames, or a canvas and
    /// restore area beyond 64 MiB, as `Exhausted`.
    pub fn open(source: Source<'_>) -> Result<Self, Refusal> {
        let (backend, timeline) = match source.format() {
            #[cfg(feature = "gif")]
            Format::Gif => {
                let index = gif::index(source.bytes(), Timeline::MAX_FRAMES as usize)?;
                let timeline = gif_timeline(&index)?;
                (
                    Backend::Gif {
                        index,
                        lzw: gif::Lzw::new(),
                    },
                    timeline,
                )
            }
            #[cfg(feature = "apng")]
            Format::Png => {
                let index = apng::index(source.bytes(), Timeline::MAX_FRAMES as usize)?;
                let timeline = apng::timeline(&index)?;
                (
                    Backend::Apng {
                        index,
                        scratch: apng::Scratch::default(),
                    },
                    timeline,
                )
            }
            _ => return Err(Refusal::Unsupported),
        };
        let screen = backend.screen();
        let restoring = backend.max_restoring_area();
        let canvas = u64::from(screen.width()) * u64::from(screen.height());
        let max_checkpoints = checkpoint_slot_limit(canvas, restoring).ok_or(Refusal::Exhausted)?;
        let cover = backend.initial_covers();
        let bytes: Box<[u8]> = source.bytes().into();
        Ok(Self {
            bytes,
            backend,
            timeline,
            canvas: Vec::new(),
            saved: Vec::new(),
            checkpoints: Vec::new(),
            max_checkpoints,
            replay_draws: 0,
            replay_work: 0,
            work_from_anchor: 0,
            anchor: 0,
            dirty: Dirty::default(),
            sums: Vec::new(),
            fuel: 0,
            #[cfg(test)]
            budget: MAX_WORK,
            held: Held::Nothing,
            cover,
            #[cfg(test)]
            work: Work::default(),
        })
    }

    #[must_use]
    pub const fn natural(&self) -> NaturalSize {
        self.backend.screen()
    }

    #[must_use]
    pub const fn timeline(&self) -> &Timeline {
        &self.timeline
    }

    /// The composite of `cue` fitted within `bound`, never upscaled. A new
    /// bound costs no recomposition.
    ///
    /// `cancel` is polled before each frame and each trial, after each row
    /// painted, saved, disposed, cleared, or read by a reduction, every 4096
    /// LZW codes, and last immediately before the result is built.
    /// Cancellation keeps every step completed so far (a trial, a clear, or a
    /// frame's save, paint, or disposal); the next call runs a step cut short
    /// again from its start, so a deadline shorter than one step never
    /// finishes.
    ///
    /// Decoding costs the codes read and the strings and pixels that reach
    /// the canvas. Everything else (saves, restores, clears, and searches)
    /// draws on 2^30 units of work per render, a unit per row, pixel, or
    /// frame visited; clearing skips rows and columns never painted.
    ///
    /// # Errors
    /// Refuses a cue of another timeline's length as `Page`, cancellation,
    /// and, as `Exhausted`, a render that spends its work. Either keeps its
    /// progress, so asking again continues; no step needs more than one
    /// render's work.
    pub fn render(
        &mut self,
        cue: Cue,
        bound: Extent,
        cancel: Cancel<'_>,
    ) -> Result<Raster, Refusal> {
        let mut reuse = Vec::new();
        self.render_into(cue, bound, &mut reuse, cancel)
    }

    /// Like [`render`](Self::render), reusing the caller's `reuse` allocation
    /// (for instance, from [`Raster::into_rgba`] on the prior frame) to avoid
    /// allocating up to 16 MiB per frame during playback.
    ///
    /// On success, the returned `Raster` takes ownership of `reuse`'s buffer,
    /// leaving `reuse` empty. On error, `reuse`'s capacity never shrinks (it
    /// may grow to `fit.byte_len()` if output writing started before
    /// cancellation); if error occurs after output writing starts, `reuse` is
    /// cleared so partial pixels are never exposed.
    ///
    /// # Errors
    /// Same as [`render`](Self::render).
    pub fn render_into(
        &mut self,
        cue: Cue,
        bound: Extent,
        reuse: &mut Vec<u8>,
        cancel: Cancel<'_>,
    ) -> Result<Raster, Refusal> {
        self.render_with_light(cue, bound, Light::Encoded, reuse, cancel)
    }

    /// Like [`render_into`](Self::render_into), selecting whether downscaling
    /// averages encoded sRGB channels (`Light::Encoded`) or exact 16-bit linear
    /// light (`Light::Linear`). Switching `light` on an already-composited
    /// frame costs no recomposition.
    ///
    /// # Errors
    /// Same as [`render`](Self::render).
    pub fn render_with_light(
        &mut self,
        cue: Cue,
        bound: Extent,
        light: Light,
        reuse: &mut Vec<u8>,
        cancel: Cancel<'_>,
    ) -> Result<Raster, Refusal> {
        if cue.frames() != self.timeline.frames() {
            return Err(Refusal::Page);
        }
        cancel.check()?;
        #[cfg(not(test))]
        {
            self.fuel = MAX_WORK;
        }
        #[cfg(test)]
        {
            self.fuel = self.budget;
        }
        self.composite(cue.index(), cancel)?;
        let natural = self.backend.screen();
        let fit = bound.fit(natural);
        reuse.clear();
        if NaturalSize::from(fit) == natural {
            if reuse.capacity() < self.canvas.len() {
                reuse.reserve_exact(self.canvas.len());
            }
            reuse.extend_from_slice(&self.canvas);
        } else {
            let layout = Layout {
                channels: 4,
                wide: false,
            };
            if let Err(refusal) = resample::reduce_into(
                &self.canvas,
                layout,
                natural,
                fit,
                light,
                Buffers {
                    sums: &mut self.sums,
                    rgba: reuse,
                },
                || cancel.check(),
            ) {
                reuse.clear();
                return Err(refusal);
            }
        }
        if let Err(refusal) = cancel.check() {
            reuse.clear();
            return Err(refusal);
        }
        let rgba = std::mem::take(reuse);
        Raster::new(fit, rgba).map_err(|_| Refusal::Backend)
    }

    /// Leaves `canvas` holding frame `target`'s composite.
    fn composite(&mut self, target: u32, cancel: Cancel<'_>) -> Result<(), Refusal> {
        if self.canvas.is_empty() {
            let screen = self.backend.screen();
            self.canvas = vec![0; 4 * screen.width() as usize * screen.height() as usize];
            self.dirty = Dirty::new(screen.height());
        }
        self.start(target, cancel)?;
        // Step forward without searching again; each step advances the state.
        loop {
            match self.held {
                Held::Frame(frame) if frame == target => return Ok(()),
                Held::Frame(frame) | Held::Disposing(frame) => {
                    self.held = Held::Disposing(frame);
                    self.dispose(frame, cancel)?;
                    let next = frame + 1;
                    self.held = Held::Beneath(next);
                    self.maybe_checkpoint(next, cancel)?;
                }
                Held::Loading { frame, .. } => {
                    self.load_checkpoint(frame, cancel)?;
                }
                Held::Beneath(frame) => {
                    // A restoring frame before the target undoes itself, so
                    // the state beneath it is the state beneath the next.
                    let next = (frame..target)
                        .find(|&next| !self.restoring(next))
                        .unwrap_or(target);
                    burn(&mut self.fuel, u64::from(next - frame) + 1)?;
                    cancel.check()?;
                    self.held = Held::Beneath(next);
                    let (_, paint_work) = self.draw(next, cancel)?;
                    self.held = Held::Frame(next);
                    self.note_drawn(next, paint_work);
                }
                Held::Part { frame, .. } => {
                    let (_, paint_work) = self.paint(frame, cancel)?;
                    self.held = Held::Frame(frame);
                    self.note_drawn(frame, paint_work);
                }
                // `start` always leaves a state at or before the target.
                Held::Nothing => return Err(Refusal::Backend),
            }
        }
    }

    /// Chooses where `composite` begins: the held state or a closer checkpoint,
    /// unless a frame known to need no history is nearer the target. With
    /// nothing to continue, untested candidates are drawn, latest first, below
    /// a cursor that only descends, so each is tried once per call and learned
    /// for good; frame 0 is fresh, so this ends.
    fn start(&mut self, target: u32, cancel: Cancel<'_>) -> Result<(), Refusal> {
        let mut cursor = target;
        loop {
            // The next frame the held state can continue to, and the lowest
            // frame worth jumping to instead.
            let (resume, floor) = match self.held {
                Held::Frame(frame) if frame == target => return Ok(()),
                Held::Frame(frame) => (Some(frame + 1), frame + 1),
                Held::Disposing(frame) => (Some(frame + 1), frame + 2),
                Held::Beneath(frame) | Held::Loading { frame, .. } | Held::Part { frame, .. } => {
                    (Some(frame), frame + 1)
                }
                Held::Nothing => (None, 0),
            };
            let resume = resume.filter(|&next| next <= target);
            let use_checkpoint = self
                .checkpoint_at_or_before(target)
                .filter(|&cp| resume.is_none_or(|next| cp > next));
            let trial = resume.is_none();
            let (floor, top) = match (use_checkpoint, trial) {
                (Some(cp), true) => (cp + 1, cursor),
                (Some(cp), false) => (cp + 1, target),
                (None, true) => (0, cursor),
                (None, false) => (floor, target),
            };
            #[cfg(test)]
            let mut inspected = 0;
            let found = (floor..=top).rev().find(|&frame| {
                #[cfg(test)]
                {
                    inspected += 1;
                }
                self.independent(frame, trial)
            });
            #[cfg(test)]
            {
                self.work.inspections += inspected;
            }
            let scanned =
                found.map_or_else(|| (top + 1).saturating_sub(floor), |start| top + 1 - start);
            burn(&mut self.fuel, u64::from(scanned) + 1)?;
            let Some(start) = found else {
                if let Some(cp) = use_checkpoint {
                    self.held = Held::Loading { frame: cp, rows: 0 };
                    self.replay_draws = 0;
                    self.replay_work = 0;
                }
                return Ok(());
            };
            cancel.check()?;
            let fresh = self.fresh(start);
            let known = fresh || self.independent(start, false);
            self.held = Held::Nothing;
            self.replay_draws = 0;
            self.replay_work = 0;
            // A frame that covers overwrites everything, so only a fresh one
            // needs the transparent canvas it is drawn on.
            if fresh {
                self.clear(cancel)?;
            }
            if known {
                self.held = Held::Beneath(start);
                self.anchor = start;
                self.work_from_anchor = 0;
            }
            // A fresh restoring frame before the target undoes itself back to
            // the transparent canvas we just established, so skip drawing it.
            if fresh && start < target && self.restoring(start) {
                return Ok(());
            }
            match self.draw(start, cancel) {
                Ok((covered, paint_work)) if covered || fresh => {
                    self.held = Held::Frame(start);
                    self.note_drawn(start, paint_work);
                    return Ok(());
                }
                // Drawn over whatever was there, it holds no true state.
                Ok(_) => {
                    self.held = Held::Nothing;
                    cursor = start - 1;
                }
                Err(refusal) => {
                    if !known {
                        self.held = Held::Nothing;
                    }
                    return Err(refusal);
                }
            }
        }
    }

    fn note_drawn(&mut self, frame: u32, paint_work: u64) {
        let restoring = self.restoring(frame);
        let work = 1_u64.saturating_add(paint_work);
        if self.independent(frame, false) {
            self.anchor = frame;
            if restoring {
                self.work_from_anchor = 0;
                self.replay_work = 0;
                self.replay_draws = 0;
            } else {
                self.work_from_anchor = work;
                self.replay_work = work;
                self.replay_draws = 1;
            }
        } else if !restoring {
            self.work_from_anchor = self.work_from_anchor.saturating_add(work);
            self.replay_work = self.replay_work.saturating_add(work);
            self.replay_draws = self.replay_draws.saturating_add(1);
        }
    }

    /// Latest checkpointed frame at or before `target`, if any.
    fn checkpoint_at_or_before(&self, target: u32) -> Option<u32> {
        let idx = self
            .checkpoints
            .partition_point(|cp| cp.frame <= target)
            .checked_sub(1)?;
        Some(self.checkpoints[idx].frame)
    }

    /// Copies the checkpoint for `frame` into `canvas` row by row, keeping
    /// `dirty` valid at every row so cancellation or exhaustion resumes cleanly.
    fn load_checkpoint(&mut self, frame: u32, cancel: Cancel<'_>) -> Result<(), Refusal> {
        let Held::Loading {
            frame: loading_frame,
            rows: mut done,
        } = self.held
        else {
            return Err(Refusal::Backend);
        };
        if loading_frame != frame {
            return Err(Refusal::Backend);
        }
        let Ok(slot) = self.checkpoints.binary_search_by_key(&frame, |cp| cp.frame) else {
            self.held = Held::Nothing;
            return Err(Refusal::Backend);
        };
        let screen = self.backend.screen();
        let stride = 4 * screen.width() as usize;
        let dirty_rows = self.checkpoints[slot].dirty_rows;
        let anchor = self.checkpoints[slot].anchor;
        let work_from_anchor = self.checkpoints[slot].work_from_anchor;
        while done < screen.height() {
            burn(&mut self.fuel, 1 + u64::from(screen.width()))?;
            cancel.check()?;
            let start = done as usize * stride;
            self.canvas[start..start + stride]
                .copy_from_slice(&self.checkpoints[slot].pixels[start..start + stride]);
            if dirty_rows.0 <= done && done < dirty_rows.1 {
                self.dirty.mark(done, 0, screen.width());
            } else {
                self.dirty.clear_row_hull(done);
            }
            done += 1;
            self.held = Held::Loading { frame, rows: done };
        }
        self.dirty.set_rows(dirty_rows);
        self.anchor = anchor;
        self.work_from_anchor = work_from_anchor;
        self.replay_draws = 0;
        self.replay_work = 0;
        #[cfg(test)]
        {
            self.work.checkpoints_loaded += 1;
        }
        self.held = Held::Beneath(frame);
        Ok(())
    }

    /// Saves `canvas` (`Held::Beneath(frame)`) as a bounded checkpoint once
    /// enough replay work has built up, thinning existing checkpoints when full.
    fn maybe_checkpoint(&mut self, frame: u32, cancel: Cancel<'_>) -> Result<(), Refusal> {
        if self.max_checkpoints == 0 {
            return Ok(());
        }
        if frame == 0 || self.independent(frame, false) {
            self.anchor = frame;
            self.work_from_anchor = 0;
            self.replay_draws = 0;
            self.replay_work = 0;
            return Ok(());
        }
        let screen = self.backend.screen();
        let copy_work = u64::from(screen.height()) * (1 + u64::from(screen.width()));
        if self.replay_draws < MIN_CHECKPOINT_STRIDE
            || self.replay_work < copy_work.saturating_mul(CHECKPOINT_WORK_FACTOR)
        {
            return Ok(());
        }
        let Err(pos) = self.checkpoints.binary_search_by_key(&frame, |cp| cp.frame) else {
            self.replay_draws = 0;
            self.replay_work = 0;
            return Ok(());
        };
        // Require at least twice a canvas copy of fuel so optional capture
        // itself completes without exhausting and leaves headroom for the next step.
        if self.fuel < copy_work.saturating_mul(2) {
            return Ok(());
        }
        let mut pixels = if self.checkpoints.len() < self.max_checkpoints {
            vec![0_u8; self.canvas.len()].into_boxed_slice()
        } else {
            let Some(evict) = self.eviction_target(frame, pos) else {
                return Ok(());
            };
            // Remove before mutating so cancellation never leaves a partial entry.
            self.checkpoints.remove(evict).pixels
        };
        let stride = 4 * screen.width() as usize;
        for y in 0..screen.height() {
            burn(&mut self.fuel, 1 + u64::from(screen.width()))?;
            cancel.check()?;
            let start = y as usize * stride;
            pixels[start..start + stride].copy_from_slice(&self.canvas[start..start + stride]);
        }
        let insert_at = self.checkpoints.partition_point(|cp| cp.frame < frame);
        self.checkpoints.insert(
            insert_at,
            Checkpoint {
                frame,
                anchor: self.anchor,
                work_from_anchor: self.work_from_anchor,
                pixels,
                dirty_rows: self.dirty.rows,
            },
        );
        self.replay_draws = 0;
        self.replay_work = 0;
        #[cfg(test)]
        {
            self.work.checkpoints_saved += 1;
        }
        Ok(())
    }

    /// Selects the checkpoint whose removal creates the smallest merged work
    /// gap, returning `None` if removing any existing checkpoint would create a
    /// larger work gap than inserting `frame` removes.
    fn eviction_target(&self, frame: u32, pos: usize) -> Option<usize> {
        let mut entries = [(0_u32, 0_u32, 0_u64); MAX_CHECKPOINTS];
        let count = self.checkpoints.len().min(MAX_CHECKPOINTS);
        for (dst, cp) in entries[..count].iter_mut().zip(&self.checkpoints) {
            *dst = (cp.frame, cp.anchor, cp.work_from_anchor);
        }
        select_eviction_victim(
            &entries[..count],
            frame,
            self.anchor,
            self.work_from_anchor,
            self.replay_work,
            pos,
        )
    }

    /// Whether `frame`'s composite needs no earlier frame: it is `fresh`, or
    /// it is known to cover the canvas, or, on `trial`, has not yet shown
    /// otherwise.
    fn independent(&self, frame: u32, trial: bool) -> bool {
        self.fresh(frame)
            || match self.cover[frame as usize] {
                Cover::Covers => true,
                Cover::Untested => trial,
                Cover::Partial => false,
            }
    }

    /// Drawn on a transparent canvas: the first frame, or one whose
    /// predecessor clears the whole canvas.
    fn fresh(&self, frame: u32) -> bool {
        frame.checked_sub(1).is_none_or(|before| {
            self.backend.disposal(before) == Disposal::Clear
                && whole(self.backend.rect(before), self.backend.screen())
        })
    }

    fn restoring(&self, frame: u32) -> bool {
        self.backend.disposal(frame) == Disposal::Restore
    }

    /// Saves what a restoring `frame` covers, then paints it: the state
    /// moves from beneath `frame` to `Part` once the save is taken.
    fn draw(&mut self, frame: u32, cancel: Cancel<'_>) -> Result<(bool, u64), Refusal> {
        self.save(frame, cancel)?;
        self.held = Held::Part {
            frame,
            rows: 0,
            covered: 0,
        };
        self.paint(frame, cancel)
    }

    /// Saves what a restoring `frame` will cover; reading leaves the canvas
    /// as it was, so a save cut short is taken again.
    fn save(&mut self, frame: u32, cancel: Cancel<'_>) -> Result<(), Refusal> {
        let screen = self.backend.screen();
        if self.restoring(frame) {
            let clip = self.backend.rect(frame).clip(screen);
            self.saved.clear();
            // Exact, so the 64 MiB budget bounds what is held.
            self.saved
                .reserve_exact(4 * clip.width as usize * clip.height as usize);
            for row in rows(clip, screen) {
                burn(&mut self.fuel, 1 + u64::from(clip.width))?;
                cancel.check()?;
                self.saved.extend_from_slice(&self.canvas[row]);
                #[cfg(test)]
                {
                    self.work.saved_rows += 1;
                }
            }
        }
        Ok(())
    }

    /// Paints `frame` over the canvas. Returns whether it covered the whole
    /// canvas without depending on prior canvas pixels plus its paint work,
    /// and records the coverage answer for an untested candidate.
    fn paint(&mut self, frame: u32, cancel: Cancel<'_>) -> Result<(bool, u64), Refusal> {
        #[cfg(test)]
        {
            self.work.draws += 1;
        }
        let Held::Part {
            frame: held_frame,
            ref mut rows,
            ref mut covered,
        } = self.held
        else {
            return Err(Refusal::Backend);
        };
        if held_frame != frame {
            return Err(Refusal::Backend);
        }
        let result = self.backend.paint(
            &self.bytes,
            frame,
            &mut self.canvas,
            &mut self.dirty,
            rows,
            covered,
            &mut self.fuel,
            cancel,
        );
        let (covered, work) = match result {
            Ok(outcome) => outcome,
            Err(refusal) => {
                // Only cancellation and exhaustion keep resumable progress; a
                // permanent failure invalidates the held composite so later
                // seeks can skip a corrupt restoring frame instead of retrying.
                if !matches!(refusal, Refusal::Cancelled | Refusal::Exhausted) {
                    self.held = Held::Nothing;
                }
                return Err(refusal);
            }
        };
        if self.cover[frame as usize] == Cover::Untested {
            self.cover[frame as usize] = if covered {
                Cover::Covers
            } else {
                Cover::Partial
            };
        }
        Ok((covered, work))
    }

    /// Applies `frame`'s disposal. Clearing and restoring are idempotent, so
    /// a disposal cut short is finished by running it again.
    fn dispose(&mut self, frame: u32, cancel: Cancel<'_>) -> Result<(), Refusal> {
        let screen = self.backend.screen();
        let clip = self.backend.rect(frame).clip(screen);
        match self.backend.disposal(frame) {
            Disposal::Keep => {}
            Disposal::Clear => {
                let fuel = &mut self.fuel;
                self.dirty
                    .clear(&mut self.canvas, screen.width(), clip, |work| {
                        burn(fuel, work)?;
                        cancel.check()
                    })?;
            }
            // Nothing to mark: the saved pixels were in the index when saved,
            // and only marks are added between a save and its restore.
            Disposal::Restore => {
                let width = 4 * clip.width as usize;
                for (row, saved) in rows(clip, screen).zip(self.saved.chunks_exact(width.max(1))) {
                    burn(&mut self.fuel, 1 + u64::from(clip.width))?;
                    cancel.check()?;
                    self.canvas[row].copy_from_slice(saved);
                }
            }
        }
        Ok(())
    }

    /// Makes the whole canvas transparent, visiting only what may be
    /// nonzero, a row at a time.
    fn clear(&mut self, cancel: Cancel<'_>) -> Result<(), Refusal> {
        let screen = self.backend.screen();
        let whole = Rect {
            left: 0,
            top: 0,
            width: screen.width(),
            height: screen.height(),
        };
        #[cfg(test)]
        {
            self.work.clears += 1;
        }
        let fuel = &mut self.fuel;
        self.dirty
            .clear(&mut self.canvas, screen.width(), whole, |work| {
                burn(fuel, work)?;
                cancel.check()
            })
    }
}

/// Spends `work` from `fuel`, refusing as `Exhausted` once it runs out.
fn burn(fuel: &mut u64, work: u64) -> Result<(), Refusal> {
    *fuel = fuel.checked_sub(work).ok_or(Refusal::Exhausted)?;
    Ok(())
}

/// Byte ranges of `clip`'s rows in a canvas of `screen`; none if it is
/// empty in either dimension.
fn rows(clip: Rect, screen: NaturalSize) -> impl Iterator<Item = std::ops::Range<usize>> {
    let (stride, width) = (4 * screen.width() as usize, 4 * clip.width as usize);
    let left = 4 * clip.left as usize;
    let height = if clip.width == 0 { 0 } else { clip.height };
    (clip.top..clip.top + height).map(move |y| {
        let start = y as usize * stride + left;
        start..start + width
    })
}

impl fmt::Debug for Animation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Animation")
            .field("natural", &self.backend.screen())
            .field("timeline", &self.timeline)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod shared_tests {
    use proptest::prelude::*;

    use super::*;

    /// Opened with a full budget, for tests that drive `composite` directly.
    pub(super) fn open(bytes: &[u8]) -> Animation {
        let mut animation = Animation::open(Source::admit(bytes).unwrap()).unwrap();
        animation.fuel = MAX_WORK;
        animation
    }

    pub(super) fn render(animation: &mut Animation, index: u32) -> Raster {
        let cue = animation.timeline().cue(index).unwrap();
        let bound = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap();
        animation.render(cue, bound, Cancel::never()).unwrap()
    }

    /// Renders `index` with a small budget until it completes, returning how
    /// many renders ran out first; each must keep its progress.
    pub(super) fn render_budgeted(bytes: &[u8], index: u32, budget: u64) -> (Raster, u32) {
        let mut animation = open(bytes);
        animation.budget = budget;
        let cue = animation.timeline().cue(index).unwrap();
        let bound = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap();
        for exhausted in 0..1000 {
            match animation.render(cue, bound, Cancel::never()) {
                Ok(raster) => return (raster, exhausted),
                Err(refusal) => assert_eq!(refusal, Refusal::Exhausted),
            }
        }
        panic!("no progress");
    }

    #[test]
    fn animation_is_send() {
        const fn assert_send<T: Send>() {}
        assert_send::<Animation>();
    }

    proptest! {
        /// The hulls cover every nonzero pixel, and a clear zeroes its whole
        /// rectangle.
        #[test]
        fn dirty_hulls_cover_paint_and_clears_zero(
            ops in prop::collection::vec((any::<bool>(), 0..12_u32, 0..12_u32, 0..13_u32, 0..13_u32), 1..60),
        ) {
            let (width, height) = (12_u32, 12_u32);
            let mut canvas = vec![0_u8; (4 * width * height) as usize];
            let mut dirty = Dirty::new(height);
            for (paint, x, y, w, h) in ops {
                let rect = Rect { left: x, top: y, width: w, height: h }
                    .clip(NaturalSize::new(width, height).unwrap());
                if paint {
                    for row in rect.top..rect.top + rect.height {
                        let at = 4 * (row * width + rect.left) as usize;
                        canvas[at..at + 4 * rect.width as usize].fill(9);
                        dirty.mark(row, rect.left, rect.left + rect.width);
                    }
                } else {
                    dirty.clear(&mut canvas, width, rect, |_| Ok(())).unwrap();
                    for row in rect.top..rect.top + rect.height {
                        let at = 4 * (row * width + rect.left) as usize;
                        prop_assert!(canvas[at..at + 4 * rect.width as usize].iter().all(|&byte| byte == 0));
                    }
                }
                for (at, pixel) in canvas.chunks(4).enumerate() {
                    let at = u32::try_from(at).unwrap();
                    let (px, py) = (at % width, at / width);
                    if pixel != [0; 4] {
                        let (start, end) = dirty.hulls[py as usize];
                        let row = dirty.rows.0 <= py && py < dirty.rows.1;
                        prop_assert!(row && start <= px && px < end, "({px}, {py}) is outside");
                    }
                }
            }
        }
    }
}

#[cfg(all(test, feature = "gif"))]
mod tests {
    use std::{borrow::Cow, sync::atomic::AtomicBool};

    use gif_oracle::{DisposalMethod, Encoder, Frame};

    use proptest::prelude::*;

    use super::{
        shared_tests::{open, render, render_budgeted},
        *,
    };
    use crate::medium::trip;

    /// Frames of `size` x `size` from `(pixels, transparent, dispose)` each.
    fn encode(size: u16, frames: &[(Vec<u8>, Option<u8>, DisposalMethod)]) -> Vec<u8> {
        let mut out = Vec::new();
        let palette: Vec<u8> = (0..48).collect();
        let mut encoder = Encoder::new(&mut out, size, size, &palette).unwrap();
        for (pixels, transparent, dispose) in frames {
            let mut frame = Frame {
                width: size,
                height: size,
                buffer: Cow::Borrowed(pixels),
                transparent: *transparent,
                dispose: *dispose,
                ..Frame::default()
            };
            frame.make_lzw_pre_encoded();
            encoder.write_lzw_pre_encoded_frame(&frame).unwrap();
        }
        drop(encoder);
        out
    }

    /// Whole-canvas opaque frames, all but the first one pixel short: each
    /// looks like a start and is not one, and the true state keeps frame 0's
    /// last pixel.
    fn almost_opaque(frames: u8) -> Vec<u8> {
        let layers: Vec<_> = (0..frames)
            .map(|at| {
                let len = if at == 0 { 64 } else { 63 };
                (vec![at % 16; len], None, DisposalMethod::Keep)
            })
            .collect();
        encode(8, &layers)
    }

    /// Playback draws each frame once; checkpoints accelerate subsequent
    /// backward and forward seeks without re-probing untested candidates.
    #[test]
    fn untested_starts_never_cost_a_resume() {
        let mut animation = open(&almost_opaque(40));
        for index in 0..40 {
            let _ = render(&mut animation, index);
        }
        assert_eq!(animation.work.draws, 40);
        assert!(
            animation.cover[1..]
                .iter()
                .all(|&cover| cover == Cover::Partial)
        );
        // Jumps to checkpoint 8 (draws 8..=10) then checkpoint 32 (draws 32..=39).
        let _ = render(&mut animation, 10);
        assert_eq!(animation.work.draws, 40 + 3);
        let _ = render(&mut animation, 39);
        assert_eq!(animation.work.draws, 40 + 3 + 8);
        assert_eq!(animation.work.checkpoints_loaded, 2);
    }

    /// A cold seek tries each untested candidate once, latest first, below a
    /// descending cursor, clearing the canvas only for the fresh start.
    #[test]
    fn a_cold_seek_tries_each_candidate_once() {
        let mut animation = open(&almost_opaque(10));
        let _ = render(&mut animation, 9);
        // Nine failed trials, then the replay of all ten frames.
        assert_eq!((animation.work.draws, animation.work.clears), (9 + 10, 1));
        let _ = render(&mut animation, 0);
        let _ = render(&mut animation, 9);
        // Frame 9 jumps to checkpoint 8 (draws 8, 9) instead of replaying 1..=9.
        assert_eq!(animation.work.draws, 19 + 1 + 2);
        assert_eq!(animation.work.checkpoints_loaded, 1);
    }

    /// Thousands of empty whole-canvas frames: the search is linear and the
    /// canvas is cleared once, not once per probe.
    #[test]
    fn empty_probes_cost_no_clears_and_one_search() {
        let layers = vec![(Vec::new(), None, DisposalMethod::Keep); 2000];
        let bytes = encode(64, &layers);
        // Empty probes complete no row, so each is preceded by a poll.
        let mut animation = open(&bytes);
        animation.canvas = vec![0; 64 * 64 * 4];
        let stop = AtomicBool::new(true);
        let refused = animation.composite(1999, Cancel::new(&stop));
        assert_eq!(
            (refused, animation.work.draws),
            (Err(Refusal::Cancelled), 0)
        );
        let mut animation = open(&bytes);
        let _ = render(&mut animation, 1999);
        let work = animation.work;
        assert_eq!((work.draws, work.clears), (1999 + 2000, 1));
        assert!(work.inspections <= 2 * 2000, "{work:?}");
        assert!(animation.checkpoints.is_empty());
        assert_eq!(work.checkpoints_saved, 0);
    }

    /// Restoring frames before the target undo themselves and are skipped,
    /// so a seek saves only what the target and the start need.
    #[test]
    fn replay_skips_restoring_frames() {
        let layers = vec![(Vec::new(), None, DisposalMethod::Previous); 500];
        let mut animation = open(&encode(64, &layers));
        let _ = render(&mut animation, 499);
        assert_eq!((animation.work.draws, animation.work.saved_rows), (1, 64));
    }

    /// Ten translucent frames, a whole-canvas restoring frame, then a 1 x 1
    /// frame: the last shows the tenth's composite but for one pixel.
    fn restoring() -> Vec<u8> {
        let mut layers: Vec<_> = (0..11_u8)
            .map(|at| {
                let pixels = (0..64).map(|p| (p + at) % 16).collect();
                let dispose = if at == 10 {
                    DisposalMethod::Previous
                } else {
                    DisposalMethod::Keep
                };
                (pixels, (at != 10).then_some(0), dispose)
            })
            .collect();
        let mut out = encode(8, &layers);
        // A 1 x 1 last frame: rewrite through the encoder with its own size.
        layers.clear();
        let mut encoder_out = Vec::new();
        {
            let palette: Vec<u8> = (0..48).collect();
            let mut encoder = Encoder::new(&mut encoder_out, 8, 8, &palette).unwrap();
            let mut frame = Frame {
                width: 1,
                height: 1,
                buffer: Cow::Owned(vec![5]),
                ..Frame::default()
            };
            frame.make_lzw_pre_encoded();
            encoder.write_lzw_pre_encoded_frame(&frame).unwrap();
        }
        // Splice its frame (after the screen and table) before the trailer.
        let frame_start = 13 + 48;
        let _ = out.pop();
        out.extend_from_slice(&encoder_out[frame_start..]);
        out
    }

    /// Cancellation keeps progress at every step: between frames, mid-paint
    /// (the save kept, not retaken), and mid-disposal (finished again).
    #[test]
    fn cancellation_keeps_progress() {
        let bytes = restoring();
        let expected = render(&mut open(&bytes), 11);
        let mut animation = open(&bytes);
        let _ = render(&mut animation, 9);
        let stop = AtomicBool::new(true);
        let refused = animation.composite(11, Cancel::new(&stop));
        assert_eq!(refused, Err(Refusal::Cancelled));
        assert_eq!(animation.held, Held::Beneath(10));
        // Frame 10 restores: take its save, then cut its paint short.
        animation.save(10, Cancel::never()).unwrap();
        animation.held = Held::Part {
            frame: 10,
            rows: 0,
            covered: 0,
        };
        assert_eq!(
            animation.paint(10, Cancel::new(&stop)),
            Err(Refusal::Cancelled)
        );
        assert_eq!(
            animation.held,
            Held::Part {
                frame: 10,
                rows: 0,
                covered: 0,
            }
        );
        // Finishing it must not save again; then cut its restore short.
        let refused = animation
            .composite(11, Cancel::never())
            .map(|()| animation.held);
        assert_eq!(refused, Ok(Held::Frame(11)));
        assert_eq!(render(&mut animation, 11).rgba(), expected.rgba());
        let mut animation = open(&bytes);
        let _ = render(&mut animation, 10);
        let refused = animation.composite(11, Cancel::new(&stop));
        assert_eq!(
            (refused, animation.held),
            (Err(Refusal::Cancelled), Held::Disposing(10))
        );
        assert_eq!(render(&mut animation, 11).rgba(), expected.rgba());
    }

    /// A frame placed by `(left, top, width, height)` with its pixels,
    /// transparent index, disposal, and interlacing.
    type Placed = (
        (u16, u16, u16, u16),
        Vec<u8>,
        Option<u8>,
        DisposalMethod,
        bool,
    );

    fn encode_placed(width: u16, height: u16, frames: &[Placed]) -> Vec<u8> {
        let mut out = Vec::new();
        let palette: Vec<u8> = (0..48).map(|at| at * 5).collect();
        let mut encoder = Encoder::new(&mut out, width, height, &palette).unwrap();
        for ((left, top, w, h), pixels, transparent, dispose, interlaced) in frames {
            let mut frame = Frame {
                left: *left,
                top: *top,
                width: *w,
                height: *h,
                buffer: Cow::Borrowed(pixels),
                transparent: *transparent,
                dispose: *dispose,
                interlaced: *interlaced,
                ..Frame::default()
            };
            frame.make_lzw_pre_encoded();
            encoder.write_lzw_pre_encoded_frame(&frame).unwrap();
        }
        drop(encoder);
        out
    }

    /// Empty near-whole Clear frames: nothing was painted, so nothing is
    /// cleared, however many there are.
    #[test]
    fn clearing_skips_what_was_never_painted() {
        let empty: Placed = (
            (0, 0, 63, 64),
            Vec::new(),
            None,
            DisposalMethod::Background,
            false,
        );
        let mut animation = open(&encode_placed(64, 64, &vec![empty.clone(); 2000]));
        let _ = render(&mut animation, 1999);
        assert_eq!(animation.dirty.written, 0);
        // A painted band cleared by its own disposal leaves nothing for the
        // clears after it.
        let band: Placed = (
            (0, 0, 10, 64),
            vec![1; 640],
            None,
            DisposalMethod::Background,
            false,
        );
        let mut frames = vec![band];
        frames.extend(vec![empty; 500]);
        let mut animation = open(&encode_placed(64, 64, &frames));
        let _ = render(&mut animation, 500);
        assert_eq!(animation.dirty.written, 640);
    }

    /// A pixel kept at the bottom and one painted and cleared at the top,
    /// again and again: each clear visits its own row, never the rows
    /// between, and a small budget still finishes, exactly.
    #[test]
    fn clears_visit_only_their_rows() {
        let bottom: Placed = ((0, 4095, 1, 1), vec![1], None, DisposalMethod::Keep, false);
        let top: Placed = (
            (0, 0, 1, 1),
            vec![2],
            None,
            DisposalMethod::Background,
            false,
        );
        let mut frames = vec![bottom];
        frames.extend(vec![top; 1000]);
        let bytes = encode_placed(1, 4096, &frames);
        let mut animation = open(&bytes);
        let expected = render(&mut animation, 1000);
        assert!(
            animation.dirty.visited <= 1000,
            "{}",
            animation.dirty.visited
        );
        let (raster, exhausted) = render_budgeted(&bytes, 1000, 1500);
        assert_eq!(raster.rgba(), expected.rgba());
        assert!((1..=4).contains(&exhausted), "{exhausted}");
    }

    /// Disposal work that painting did not pay for is budgeted per render:
    /// a seek that needs more runs out, keeps its progress, and finishes
    /// exactly when asked again.
    #[test]
    fn disposal_work_is_budgeted_and_resumable() {
        // Edge columns, then a clear of all but the last column.
        let left: Placed = (
            (0, 0, 1, 64),
            vec![1; 64],
            None,
            DisposalMethod::Keep,
            false,
        );
        let right: Placed = (
            (63, 0, 1, 64),
            vec![2; 64],
            None,
            DisposalMethod::Keep,
            false,
        );
        let clear: Placed = (
            (0, 0, 63, 64),
            Vec::new(),
            None,
            DisposalMethod::Background,
            false,
        );
        let cycle = [left, right, clear];
        let frames: Vec<_> = cycle.iter().cycle().take(900).cloned().collect();
        let bytes = encode_placed(64, 64, &frames);
        let expected = render(&mut open(&bytes), 899);
        let (raster, exhausted) = render_budgeted(&bytes, 899, 50_000);
        assert_eq!(raster.rgba(), expected.rgba());
        assert!(exhausted > 0);
        // One painted column, then clears beside it that visit every row.
        let beside: Placed = (
            (1, 0, 1, 512),
            Vec::new(),
            None,
            DisposalMethod::Background,
            false,
        );
        let mut frames = vec![(
            (0, 0, 1, 512),
            vec![1; 512],
            None,
            DisposalMethod::Keep,
            false,
        )];
        frames.extend(vec![beside; 600]);
        let bytes = encode_placed(2, 512, &frames);
        let expected = render(&mut open(&bytes), 600);
        let (raster, exhausted) = render_budgeted(&bytes, 600, 20_000);
        assert_eq!(raster.rgba(), expected.rgba());
        assert!(exhausted >= 600 * 512 / 20_000, "{exhausted}");
    }

    /// A rectangle wholly beside the canvas costs its disposal nothing,
    /// however tall.
    #[test]
    fn off_canvas_rectangles_cost_nothing_to_dispose() {
        let first: Placed = (
            (0, 0, 1, 512),
            vec![1; 512],
            None,
            DisposalMethod::Keep,
            false,
        );
        let beside: Placed = (
            (5, 0, 3, 512),
            Vec::new(),
            None,
            DisposalMethod::Background,
            false,
        );
        let mut frames = vec![first];
        frames.extend(vec![beside; 1000]);
        let mut animation = open(&encode_placed(1, 512, &frames));
        let _ = trip::take();
        let _ = render(&mut animation, 1000);
        let polls = trip::take();
        assert!(polls < 512 + 4 * 1001, "{polls} polls");
        // Restoring ones, played in order, save and restore nothing.
        let beside: Placed = (
            (5, 0, 3, 512),
            Vec::new(),
            None,
            DisposalMethod::Previous,
            false,
        );
        let mut frames = vec![frames[0].clone()];
        frames.extend(vec![beside; 200]);
        let mut animation = open(&encode_placed(1, 512, &frames));
        let _ = trip::take();
        for index in 0..=200 {
            let _ = render(&mut animation, index);
        }
        let polls = trip::take();
        assert!(polls < 512 + 8 * 201, "{polls} polls");
    }

    /// Bounded canvas checkpoints keep backward scrubbing cheap on long
    /// no-sync animations and thin smoothly when the slot cap is reached.
    #[test]
    fn checkpoints_bound_backward_scrub_and_thin_within_cap() {
        let bytes = almost_opaque(200);
        let mut oracle = open(&bytes);
        let expected: Vec<Vec<u8>> = (0..200)
            .map(|i| render(&mut oracle, i).into_rgba())
            .collect();

        let mut anim = open(&bytes);
        assert_eq!(anim.max_checkpoints, MAX_CHECKPOINTS);
        let _ = render(&mut anim, 199);
        assert!(anim.checkpoints.len() <= MAX_CHECKPOINTS);
        assert!(anim.checkpoints.windows(2).all(|w| w[0].frame < w[1].frame));
        let before_scrub = anim.work.draws;
        for i in (0..200_u32).rev() {
            assert_eq!(render(&mut anim, i).into_rgba(), expected[i as usize]);
        }
        let scrub_draws = anim.work.draws - before_scrub;
        // Without checkpoints, scrubbing 199..=0 draws ~19,900 frames.
        assert!(scrub_draws < 3_000, "{scrub_draws} scrub draws");
        assert!(anim.work.checkpoints_loaded > 0);

        // Tighter cap (4 slots) thins evenly across 0..200 with bounded gap.
        let mut four = open(&bytes);
        four.max_checkpoints = 4;
        let _ = render(&mut four, 199);
        assert_eq!(four.checkpoints.len(), 4);
        assert!(four.checkpoints.windows(2).all(|w| w[0].frame < w[1].frame));
        let mut prev = 0;
        let mut max_gap = 0;
        for cp in &four.checkpoints {
            max_gap = max_gap.max(cp.frame - prev);
            prev = cp.frame;
        }
        max_gap = max_gap.max(200 - prev);
        assert!(
            max_gap <= 72,
            "max gap {max_gap}: {:?}",
            four.checkpoints.iter().map(|c| c.frame).collect::<Vec<_>>()
        );

        // Single-slot cap advances on power-of-two work schedule instead of sticking at 8.
        let mut one = open(&bytes);
        one.max_checkpoints = 1;
        let _ = render(&mut one, 199);
        assert_eq!(one.checkpoints.len(), 1);
        assert!(
            (64..=150).contains(&one.checkpoints[0].frame),
            "single checkpoint at {}",
            one.checkpoints[0].frame
        );
        assert_eq!(render(&mut one, 150).into_rgba(), expected[150]);
        assert_eq!(one.work.checkpoints_loaded, 1);
    }

    /// Checkpoint slot count is derived from the remaining 64 MiB budget after
    /// the canvas and largest restore buffer.
    #[test]
    fn checkpoint_budget_respects_64mib_cap() {
        let gif_header = |w: u16, h: u16, restore_whole: bool| -> Vec<u8> {
            let mut out = Vec::new();
            let mut encoder =
                gif_oracle::Encoder::new(&mut out, w, h, &[0, 0, 0, 255, 255, 255]).unwrap();
            let mut frame = gif_oracle::Frame::default();
            frame.width = if restore_whole { w } else { 1 };
            frame.height = if restore_whole { h } else { 1 };
            frame.dispose = if restore_whole {
                DisposalMethod::Previous
            } else {
                DisposalMethod::Keep
            };
            frame.buffer = vec![1; usize::from(frame.width) * usize::from(frame.height)].into();
            encoder.write_frame(&frame).unwrap();
            drop(encoder);
            out
        };
        // 4096 x 4096 = 64 MiB canvas -> 0 spare slots.
        assert_eq!(open(&gif_header(4096, 4096, false)).max_checkpoints, 0);
        // 2048 x 2048 = 16 MiB canvas, no restore -> 3 spare slots (16 + 3*16 = 64 MiB).
        assert_eq!(open(&gif_header(2048, 2048, false)).max_checkpoints, 3);
        // 2048 x 2048 = 16 MiB canvas + 16 MiB restore -> 2 spare slots (16 + 16 + 2*16 = 64 MiB).
        assert_eq!(open(&gif_header(2048, 2048, true)).max_checkpoints, 2);
    }

    /// A same-anchor candidate inserted immediately before a later-anchor
    /// checkpoint must be scored by the actual merged gap (`work_from_anchor - prev`)
    /// rather than the different-anchor tail fallback.
    #[test]
    fn checkpoint_eviction_scores_same_anchor_candidate_before_anchor_boundary() {
        let entries = [(8_u32, 0_u32, 2400_u64), (16, 0, 3200), (40, 32, 800)];
        // Candidate (frame 24, anchor 0, work 6400) sits between frame 16 (anchor 0)
        // and frame 40 (anchor 32), with replay_work = 3200 and pos = 2.
        // Evicting frame 16 leaves merged gap 6400 - 2400 = 4000 (> gain 3200);
        // evicting frame 8 leaves merged gap 3200 - 0 = 3200 (<= gain 3200).
        let victim = select_eviction_victim(&entries, 24, 0, 6400, 3200, 2);
        assert_eq!(victim, Some(0));
    }

    /// Cancelling or exhausting at any poll during checkpoint capture or load
    /// (including scrubbing earlier mid-load) preserves exact pixels and dirty hulls.
    #[test]
    fn checkpoint_capture_load_and_mid_load_cancel_preserve_exact_pixels() {
        let bytes = almost_opaque(16);
        let mut oracle = open(&bytes);
        let expected: Vec<Vec<u8>> = (0..16)
            .map(|i| render(&mut oracle, i).into_rgba())
            .collect();
        let whole = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap();

        // Cancel at every poll while playing 0 -> 15 (capturing checkpoint 8).
        let mut probe = open(&bytes);
        let cue15 = probe.timeline().cue(15).unwrap();
        let _ = trip::take();
        let _ = probe.render(cue15, whole, Cancel::never()).unwrap();
        let polls = trip::take();
        assert_eq!(probe.work.checkpoints_saved, 1);
        for after in 0..=polls {
            let mut anim = open(&bytes);
            trip::arm(Some(after));
            let res = anim.render(cue15, whole, Cancel::never());
            trip::arm(None);
            if after < polls {
                assert_eq!(res.unwrap_err(), Refusal::Cancelled);
            }
            assert_eq!(
                anim.render(cue15, whole, Cancel::never())
                    .unwrap()
                    .into_rgba(),
                expected[15]
            );
        }

        // Cancel at every poll during backward seek 15 -> 12 (loading checkpoint 8).
        let cue12 = probe.timeline().cue(12).unwrap();
        let cue3 = probe.timeline().cue(3).unwrap();
        let _ = trip::take();
        let _ = probe.render(cue12, whole, Cancel::never()).unwrap();
        let load_polls = trip::take();
        assert_eq!(probe.work.checkpoints_loaded, 1);
        for after in 0..=load_polls {
            // Exercise both resuming `12` and scrubbing further back to `3` at every load poll.
            for (next_cue, want) in [(cue12, &expected[12]), (cue3, &expected[3])] {
                let mut anim = open(&bytes);
                let _ = anim.render(cue15, whole, Cancel::never()).unwrap();
                trip::arm(Some(after));
                let res = anim.render(cue12, whole, Cancel::never());
                trip::arm(None);
                if after < load_polls {
                    assert_eq!(res.unwrap_err(), Refusal::Cancelled);
                }
                assert_eq!(
                    anim.render(next_cue, whole, Cancel::never())
                        .unwrap()
                        .into_rgba(),
                    *want
                );
            }
        }

        // Budget smaller than one canvas copy pauses mid-load in Held::Loading and resumes.
        let layers: Vec<_> = (0..12_u8)
            .map(|at| {
                (
                    vec![at % 16; 32 * 32 - usize::from(at > 0)],
                    None,
                    DisposalMethod::Keep,
                )
            })
            .collect();
        let big = encode(32, &layers);
        let exp10 = render(&mut open(&big), 10).into_rgba();
        let mut anim = open(&big);
        let _ = render(&mut anim, 11);
        assert_eq!(anim.checkpoints.len(), 1);
        anim.budget = 250;
        let cue10 = anim.timeline().cue(10).unwrap();
        assert_eq!(
            anim.render(cue10, whole, Cancel::never()).unwrap_err(),
            Refusal::Exhausted
        );
        assert!(matches!(anim.held, Held::Loading { frame: 8, rows } if rows > 0 && rows < 32));
        anim.budget = MAX_WORK;
        assert_eq!(
            anim.render(cue10, whole, Cancel::never())
                .unwrap()
                .into_rgba(),
            exp10
        );
    }

    /// Loading a checkpoint onto a canvas whose rows were previously cleared
    /// re-marks those rows dirty so a subsequent fresh clear zeroes them.
    #[test]
    fn checkpoint_load_restores_dirty_hulls_for_cleared_rows() {
        let mut layers: Vec<Placed> = (0..12_u8)
            .map(|at| {
                (
                    (0, 0, 8, 8),
                    vec![at + 1; 63],
                    None,
                    DisposalMethod::Keep,
                    false,
                )
            })
            .collect();
        // Frame 0 paints only row 7 so rows 0..7 must be transparent on frame 0.
        layers[0] = ((0, 7, 8, 1), vec![1; 8], None, DisposalMethod::Keep, false);
        // Frame 8 and 9 only paint row 7, so rows 0..7 come solely from checkpoint 8.
        layers[8] = ((0, 7, 8, 1), vec![4; 8], None, DisposalMethod::Keep, false);
        layers[9] = ((0, 7, 8, 1), vec![5; 8], None, DisposalMethod::Keep, false);
        // Frame 10 clears rows 0..7 (leaving their dirty hulls empty on frame 11).
        layers[10] = (
            (0, 0, 8, 7),
            vec![2; 56],
            None,
            DisposalMethod::Background,
            false,
        );
        layers[11] = ((0, 7, 8, 1), vec![3; 8], None, DisposalMethod::Keep, false);
        let bytes = encode_placed(8, 8, &layers);
        let exp0 = render(&mut open(&bytes), 0).into_rgba();
        let exp9 = render(&mut open(&bytes), 9).into_rgba();

        let mut anim = open(&bytes);
        let _ = render(&mut anim, 11);
        assert_eq!(anim.checkpoints.len(), 1);
        assert!(anim.dirty.hulls[..7].iter().all(|&(s, e)| s >= e));
        // Loading checkpoint 8 restores nonzero pixels on rows 0..7.
        assert_eq!(render(&mut anim, 9).into_rgba(), exp9);
        // Fresh clear for frame 0 must zero all of rows 0..7.
        assert_eq!(render(&mut anim, 0).into_rgba(), exp0);
    }

    /// Restoring frames played sequentially never earn checkpoint credit, and
    /// optional capture is skipped when remaining fuel is below two canvas copies.
    #[test]
    fn sequential_restoring_and_tight_budget_capture_rules() {
        // Restore-only sequential playback earns zero checkpoints.
        let restore_only: Vec<_> = (0..12_u8)
            .map(|at| (vec![at % 16; 64], None, DisposalMethod::Previous))
            .collect();
        let mut anim = open(&encode(8, &restore_only));
        for i in 0..12 {
            let _ = render(&mut anim, i);
        }
        assert!(anim.checkpoints.is_empty());

        // Mixed sequence with fewer than 8 non-restoring draws earns zero checkpoints.
        let mut mixed = Vec::new();
        for i in 0..15_u8 {
            let dispose = if i < 5 {
                DisposalMethod::Keep
            } else {
                DisposalMethod::Previous
            };
            mixed.push((vec![i % 16; 63], None, dispose));
        }
        let mut anim = open(&encode(8, &mixed));
        for i in 0..15 {
            let _ = render(&mut anim, i);
        }
        assert!(anim.checkpoints.is_empty());

        // Tight budget (< 2 * copy_work = 144 on 8x8) skips optional capture and
        // completes just like a cache-disabled animation.
        let bytes = almost_opaque(10);
        let whole = Extent::new(8, 8).unwrap();
        let mut tight = open(&bytes);
        let mut uncached = open(&bytes);
        uncached.max_checkpoints = 0;
        for i in 0..8 {
            let _ = render(&mut tight, i);
            let _ = render(&mut uncached, i);
        }
        let cue8 = tight.timeline().cue(8).unwrap();
        tight.budget = 100;
        uncached.budget = 100;
        assert_eq!(
            tight
                .render(cue8, whole, Cancel::never())
                .unwrap()
                .into_rgba(),
            uncached
                .render(cue8, whole, Cancel::never())
                .unwrap()
                .into_rgba()
        );
        assert!(tight.checkpoints.is_empty());

        // With fuel >= 2 * copy_work, capture completes cleanly.
        let mut ample = open(&bytes);
        for i in 0..8 {
            let _ = render(&mut ample, i);
        }
        ample.budget = 200;
        let _ = ample.render(cue8, whole, Cancel::never()).unwrap();
        assert_eq!(ample.checkpoints.len(), 1);
    }

    /// `render_into` reuses both caller pixel buffers and internal downscaling
    /// accumulators with zero reallocation across exact and fitted frames, and
    /// preserves buffer capacity across every refusal and cancellation point.
    #[test]
    fn render_into_reuses_allocation_and_preserves_capacity_on_errors() {
        let layers: Vec<_> = (0..6_u8)
            .map(|at| (vec![(at + 1) % 16; 16 * 16], None, DisposalMethod::Keep))
            .collect();
        let bytes = encode(16, &layers);
        let exact = Extent::new(16, 16).unwrap();
        let fitted = Extent::new(7, 7).unwrap();

        // Exact-fit playback reuses the exact same allocation across frames.
        let mut anim = open(&bytes);
        let mut oracle = open(&bytes);
        let mut buf = Vec::with_capacity(exact.byte_len());
        buf.extend_from_slice(&[0xAB; 12]); // stale bytes must be cleared
        let ptr = buf.as_ptr();
        for i in 0..6 {
            let cue = anim.timeline().cue(i).unwrap();
            let got = anim
                .render_into(cue, exact, &mut buf, Cancel::never())
                .unwrap();
            let want = oracle.render(cue, exact, Cancel::never()).unwrap();
            assert_eq!(got.extent(), want.extent());
            assert_eq!(got.rgba(), want.rgba());
            assert_eq!(got.rgba().as_ptr(), ptr);
            assert_eq!(buf.len(), 0);
            buf = got.into_rgba();
        }

        // Downscaled playback reuses both `buf` and `anim.sums`, and preserves
        // `buf` across cancel-at-every-poll (including inside `reduce_into` and
        // the final check).
        let cue5 = anim.timeline().cue(5).unwrap();
        let want5 = oracle.render(cue5, fitted, Cancel::never()).unwrap();
        let first_down = anim
            .render_into(cue5, fitted, &mut buf, Cancel::never())
            .unwrap();
        assert_eq!(first_down.rgba(), want5.rgba());
        assert_eq!(first_down.rgba().as_ptr(), ptr);
        let sums_ptr = anim.sums.as_ptr();
        buf = first_down.into_rgba();

        let _ = trip::take();
        let _ = anim
            .render_into(cue5, fitted, &mut buf, Cancel::never())
            .unwrap();
        let polls = trip::take();
        assert!(polls >= 16, "{polls}");
        buf = Vec::with_capacity(exact.byte_len());
        let retry_ptr = buf.as_ptr();
        for after in 0..=polls {
            let mut sub = open(&bytes);
            let _ = sub.render(cue5, exact, Cancel::never()).unwrap();
            trip::arm(Some(after));
            let res = sub.render_into(cue5, fitted, &mut buf, Cancel::never());
            trip::arm(None);
            if after < polls {
                assert_eq!(res.unwrap_err(), Refusal::Cancelled);
                assert_eq!(buf.as_ptr(), retry_ptr);
                assert!(buf.capacity() >= exact.byte_len());
                if after > 0 {
                    assert_eq!(buf.len(), 0);
                }
            } else {
                let r = res.unwrap();
                assert_eq!(r.rgba().as_ptr(), retry_ptr);
                assert_eq!(r.rgba(), want5.rgba());
                buf = r.into_rgba();
            }
        }
        // Foreign cue and preset cancel leave `buf` allocation intact.
        let other = open(&encode(4, &layers[..2]));
        let foreign = other.timeline().first();
        assert_eq!(
            anim.render_into(foreign, fitted, &mut buf, Cancel::never())
                .unwrap_err(),
            Refusal::Page
        );
        assert_eq!(buf.as_ptr(), retry_ptr);
        assert_eq!(anim.sums.as_ptr(), sums_ptr);

        // Undersized (empty) `reuse` cancelled after output growth in both
        // exact-fit and downscaled paths is cleared, retains grown capacity,
        // and is reused without reallocating on retry.
        for bound in [exact, fitted] {
            let mut sub = open(&bytes);
            let _ = sub.render(cue5, exact, Cancel::never()).unwrap();
            let mut empty = Vec::new();
            let _ = trip::take();
            let want = sub
                .render_into(cue5, bound, &mut empty, Cancel::never())
                .unwrap();
            let bound_polls = trip::take();
            let mut empty = Vec::new();
            trip::arm(Some(bound_polls - 1));
            assert_eq!(
                sub.render_into(cue5, bound, &mut empty, Cancel::never())
                    .unwrap_err(),
                Refusal::Cancelled
            );
            trip::arm(None);
            assert_eq!(empty.len(), 0);
            assert!(empty.capacity() >= bound.byte_len());
            let grown_ptr = empty.as_ptr();
            let retried = sub
                .render_into(cue5, bound, &mut empty, Cancel::never())
                .unwrap();
            assert_eq!(retried.rgba().as_ptr(), grown_ptr);
            assert_eq!(retried.rgba(), want.rgba());
        }
    }

    /// Switching between `Light::Encoded` and `Light::Linear` on the same frame
    /// costs no recomposition and reuses the caller's pixel buffer.
    #[test]
    fn render_with_light_switches_without_recomposition() {
        // 4x4 checkerboard of black (index 0) and white (index 1).
        let palette = [0, 0, 0, 255, 255, 255];
        let mut out = Vec::new();
        let mut encoder = gif_oracle::Encoder::new(&mut out, 4, 4, &palette).unwrap();
        let frame = gif_oracle::Frame {
            width: 4,
            height: 4,
            buffer: (0..16)
                .map(|i| u8::from(((i / 4) + (i % 4)) % 2 != 0))
                .collect::<Vec<_>>()
                .into(),
            ..Default::default()
        };
        encoder.write_frame(&frame).unwrap();
        drop(encoder);

        let mut anim = open(&out);
        let cue = anim.timeline().first();
        let small = Extent::new(1, 1).unwrap();
        let mut buf = Vec::with_capacity(small.byte_len());
        let ptr = buf.as_ptr();
        let enc = anim
            .render_with_light(cue, small, Light::Encoded, &mut buf, Cancel::never())
            .unwrap();
        assert_eq!(enc.rgba(), [128, 128, 128, 255]);
        assert_eq!(enc.rgba().as_ptr(), ptr);
        assert_eq!(anim.work.draws, 1);

        buf = enc.into_rgba();
        let lin = anim
            .render_with_light(cue, small, Light::Linear, &mut buf, Cancel::never())
            .unwrap();
        assert_eq!(lin.rgba(), [188, 188, 188, 255]);
        assert_eq!(lin.rgba().as_ptr(), ptr);
        assert_eq!(anim.work.draws, 1);
    }

    fn placed(width: u16, height: u16) -> impl Strategy<Value = Placed> {
        let rect = prop_oneof![
            Just((0, 0, width, height)),
            (0..=width, 0..=height, 1..=width + 2, 1..=height + 2),
        ];
        let dispose = prop_oneof![
            Just(DisposalMethod::Keep),
            Just(DisposalMethod::Background),
            Just(DisposalMethod::Previous),
        ];
        (
            rect,
            prop::option::weighted(0.3, 0..20_u8),
            dispose,
            any::<bool>(),
            any::<bool>(),
        )
            .prop_flat_map(
                |((left, top, w, h), transparent, dispose, interlaced, short)| {
                    let area = usize::from(w) * usize::from(h);
                    let len = if short { 0..area } else { area..area + 1 };
                    prop::collection::vec(0..20_u8, len).prop_map(move |pixels| {
                        ((left, top, w, h), pixels, transparent, dispose, interlaced)
                    })
                },
            )
    }

    fn animation() -> impl Strategy<Value = (u16, u16, Vec<Placed>)> {
        (2..=8_u16, 2..=8_u16).prop_flat_map(|(width, height)| {
            (
                Just(width),
                Just(height),
                prop::collection::vec(placed(width, height), 2..=6),
            )
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(48))]

        /// Cancel at every poll of a render, from a cold or warm state, then
        /// ask again for the same frame, then elsewhere: always exact.
        #[test]
        fn cancelling_at_any_poll_loses_nothing(
            (width, height, frames) in animation(),
            prior in any::<prop::sample::Index>(),
            target in any::<prop::sample::Index>(),
            warm in any::<bool>(),
        ) {
            let bytes = encode_placed(width, height, &frames);
            let count = frames.len();
            let mut fresh = open(&bytes);
            let expected: Vec<Vec<u8>> = (0..count)
                .map(|at| render(&mut fresh, u32::try_from(at).unwrap()).into_rgba())
                .collect();
            let (prior, target) = (prior.index(count), target.index(count));
            let prepare = || {
                let mut animation = open(&bytes);
                if warm {
                    let _ = render(&mut animation, u32::try_from(prior).unwrap());
                }
                animation
            };
            let cue = |animation: &Animation, at: usize| {
                animation.timeline().cue(u32::try_from(at).unwrap()).unwrap()
            };
            let whole = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap();
            let mut probe = prepare();
            let _ = trip::take();
            let _ = probe.render(cue(&probe, target), whole, Cancel::never()).unwrap();
            let polls = trip::take();
            for after in 0..=polls {
                let mut animation = prepare();
                trip::arm(Some(after));
                let outcome = animation.render(cue(&animation, target), whole, Cancel::never());
                trip::arm(None);
                if after < polls {
                    prop_assert_eq!(outcome.unwrap_err(), Refusal::Cancelled);
                }
                let again = animation.render(cue(&animation, target), whole, Cancel::never());
                prop_assert_eq!(again.unwrap().into_rgba(), expected[target].clone());
                let other = (target + 1) % count;
                let elsewhere = animation.render(cue(&animation, other), whole, Cancel::never());
                prop_assert_eq!(elsewhere.unwrap().into_rgba(), expected[other].clone());
            }
        }
    }

    /// A trial refused before or while it draws leaves nothing to resume.
    #[test]
    fn a_cancelled_trial_leaves_nothing() {
        let bytes = almost_opaque(10);
        let expected = render(&mut open(&bytes), 9);
        assert_eq!(&expected.rgba()[252..], [0, 1, 2, 255]);
        let mut animation = open(&bytes);
        animation.canvas = vec![0; 8 * 8 * 4];
        let stop = AtomicBool::new(true);
        let refused = animation.composite(9, Cancel::new(&stop));
        assert_eq!(
            (refused, animation.held),
            (Err(Refusal::Cancelled), Held::Nothing)
        );
        assert_eq!(render(&mut animation, 9).rgba(), expected.rgba());
        // Cut short inside the trial's paint, after its first row: the trial
        // must not be resumed over a canvas that is not the state beneath it.
        let mut animation = open(&bytes);
        // Polls: the render's first, the trial's, then its first row.
        trip::arm(Some(2));
        let cue = animation.timeline().cue(9).unwrap();
        let bound = Extent::new(8, 8).unwrap();
        let refused = animation.render(cue, bound, Cancel::never());
        trip::arm(None);
        assert_eq!(
            (refused.unwrap_err(), animation.held),
            (Refusal::Cancelled, Held::Nothing)
        );
        assert_eq!(render(&mut animation, 9).rgba(), expected.rgba());
    }

    /// An empty-output stream of clear codes is still cancellable.
    #[test]
    fn clear_codes_poll_cancellation() {
        let mut bytes = encode(8, &[(vec![1; 64], None, DisposalMethod::Keep)]);
        let _ = bytes.pop();
        // A second frame: min code 2, then 255-byte blocks of clear codes.
        bytes.extend_from_slice(&[0x2C, 0, 0, 0, 0, 8, 0, 8, 0, 0, 2]);
        for _ in 0..200 {
            bytes.push(255);
            // Clear (4) at width 3, packed: 100 100 100 100 100 100 100 100.
            bytes.extend([0x24, 0x49, 0x92].repeat(85));
        }
        bytes.extend_from_slice(&[0, 0x3B]);
        let mut animation = open(&bytes);
        let _ = render(&mut animation, 0);
        let stop = AtomicBool::new(true);
        animation.held = Held::Beneath(1);
        assert_eq!(
            animation.draw(1, Cancel::new(&stop)),
            Err(Refusal::Cancelled)
        );
        assert_eq!(
            render(&mut animation, 1).rgba(),
            render(&mut open(&bytes), 1).rgba()
        );
    }
}

#[cfg(all(test, feature = "apng"))]
mod apng_tests {
    use png::{BitDepth, BlendOp, ColorType, DisposeOp, Encoder};

    use proptest::prelude::*;

    use super::{
        shared_tests::{open, render, render_budgeted},
        *,
    };
    use crate::medium::trip;

    type ApngFrame = ((u32, u32, u32, u32), Vec<u8>, DisposeOp, BlendOp);

    fn encode_apng(width: u32, height: u32, frames: &[ApngFrame]) -> Vec<u8> {
        let mut out = Vec::new();
        let mut encoder = Encoder::new(&mut out, width, height);
        encoder.set_color(ColorType::Rgba);
        encoder.set_depth(BitDepth::Eight);
        encoder
            .set_animated(u32::try_from(frames.len()).unwrap(), 0)
            .unwrap();
        let sep = frames[0].0 != (0, 0, width, height);
        if sep {
            encoder.set_sep_def_img(true).unwrap();
        }
        let mut writer = encoder.write_header().unwrap();
        if sep {
            writer
                .write_image_data(&vec![0; (4 * width * height) as usize])
                .unwrap();
        }
        for &((x, y, w, h), ref pixels, dispose, blend) in frames {
            writer.set_frame_position(0, 0).unwrap();
            writer.set_frame_dimension(w, h).unwrap();
            writer.set_frame_position(x, y).unwrap();
            writer.set_dispose_op(dispose).unwrap();
            writer.set_blend_op(blend).unwrap();
            writer.set_frame_delay(1, 10).unwrap();
            writer.write_image_data(pixels).unwrap();
        }
        writer.finish().unwrap();
        out
    }

    /// Whole-canvas `BlendOp::Source` frames are known independent from the
    /// header alone: cold and warm seeks jump straight to them with no
    /// trial and no clear.
    #[test]
    fn blend_source_jumps_without_trial_or_clear() {
        let solid = |rgba: [u8; 4]| rgba.repeat(16);
        let frames = vec![
            (
                (0, 0, 4, 4),
                solid([10, 20, 30, 255]),
                DisposeOp::None,
                BlendOp::Over,
            ),
            (
                (0, 0, 4, 4),
                solid([40, 50, 60, 128]),
                DisposeOp::None,
                BlendOp::Over,
            ),
            (
                (0, 0, 4, 4),
                solid([70, 80, 90, 90]),
                DisposeOp::None,
                BlendOp::Source,
            ),
            (
                (0, 0, 4, 4),
                solid([100, 110, 120, 128]),
                DisposeOp::None,
                BlendOp::Over,
            ),
        ];
        let bytes = encode_apng(4, 4, &frames);
        let mut anim = open(&bytes);
        assert_eq!(anim.cover[2], Cover::Covers);
        let expected = render(&mut open(&bytes), 3);
        let _ = render(&mut anim, 0);
        // Warm seek from 0 to 3 jumps straight to frame 2, skipping frame 1.
        let got = render(&mut anim, 3);
        assert_eq!(got.rgba(), expected.rgba());
        assert_eq!((anim.work.draws, anim.work.clears), (1 + 2, 1));
        // Cold seek to 2 (the BlendOp::Source frame itself): zero trials, zero clears.
        let mut cold = open(&bytes);
        assert_eq!(
            render(&mut cold, 2).rgba(),
            render(&mut open(&bytes), 2).rgba()
        );
        assert_eq!((cold.work.draws, cold.work.clears), (1, 0));
        // Cold seek to 3 tries untested frame 3 once, then jumps to frame 2 and replays 3.
        let mut cold = open(&bytes);
        assert_eq!(render(&mut cold, 3).rgba(), expected.rgba());
        assert_eq!((cold.work.draws, cold.work.clears), (3, 0));
    }

    /// Whole-canvas `BlendOp::Over` frames with an alpha channel start
    /// untested: an opaque one becomes `Covers` and a translucent one
    /// becomes `Partial`; a cancelled trial leaves `Held::Nothing`.
    #[test]
    fn blend_over_trials_learn_and_cancelled_trial_leaves_nothing() {
        let opaque = |r: u8| [r, 10, 20, 255].repeat(16);
        let mut semi = opaque(50);
        semi[63] = 128;
        let frames = vec![
            ((0, 0, 4, 4), opaque(10), DisposeOp::None, BlendOp::Over),
            ((0, 0, 4, 4), opaque(20), DisposeOp::None, BlendOp::Over),
            ((0, 0, 4, 4), semi.clone(), DisposeOp::None, BlendOp::Over),
            ((0, 0, 4, 4), semi, DisposeOp::None, BlendOp::Over),
        ];
        let bytes = encode_apng(4, 4, &frames);
        let expected = render(&mut open(&bytes), 3);
        let mut anim = open(&bytes);
        assert_eq!(anim.cover[1], Cover::Untested);
        assert_eq!(anim.cover[2], Cover::Untested);
        // Cold seek to 3: tries 3 (partial), 2 (partial), 1 (covers!), then replays 2 and 3.
        assert_eq!(render(&mut anim, 3).rgba(), expected.rgba());
        assert_eq!(anim.cover[1], Cover::Covers);
        assert_eq!(anim.cover[2], Cover::Partial);
        assert_eq!(anim.cover[3], Cover::Partial);
        assert_eq!((anim.work.draws, anim.work.clears), (5, 0));

        // Cancelling mid-trial leaves `Held::Nothing` so it is never resumed over garbage.
        let mut anim = open(&bytes);
        trip::arm(Some(3));
        let cue = anim.timeline().cue(3).unwrap();
        let bound = Extent::new(4, 4).unwrap();
        let refused = anim.render(cue, bound, Cancel::never());
        trip::arm(None);
        assert_eq!(
            (refused.unwrap_err(), anim.held),
            (Refusal::Cancelled, Held::Nothing)
        );
        assert_eq!(render(&mut anim, 3).rgba(), expected.rgba());
    }

    /// Restoring APNG frames before the target undo themselves and are skipped.
    #[test]
    fn restoring_frames_are_skipped_and_frame_zero_normalizes() {
        let mut frames = vec![(
            (0, 0, 8, 8),
            [200, 100, 50, 255].repeat(64),
            DisposeOp::Previous,
            BlendOp::Source,
        )];
        // Frames 1..=20 are restoring overlays; frame 0 normalized to Clear so frame 1 is fresh.
        for i in 1..=20_u8 {
            frames.push((
                (0, 0, 8, 8),
                [i, 0, 0, 128].repeat(64),
                DisposeOp::Previous,
                BlendOp::Over,
            ));
        }
        let bytes = encode_apng(8, 8, &frames);
        let mut anim = open(&bytes);
        let expected = render(&mut open(&bytes), 20);
        let got = render(&mut anim, 20);
        assert_eq!(got.rgba(), expected.rgba());
        // Frame 1 is fresh (frame 0 normalized to Clear) and restoring, so it
        // and frames 2..20 are skipped without decoding; only frame 20 draws.
        assert_eq!((anim.work.draws, anim.work.saved_rows), (1, 8));
    }

    /// Disposal work on APNG is budgeted per render and resumable.
    #[test]
    fn disposal_work_is_budgeted_and_resumable() {
        let mut frames = vec![(
            (0, 0, 1, 256),
            [10, 20, 30, 255].repeat(256),
            DisposeOp::None,
            BlendOp::Source,
        )];
        // Clears beside the painted column visit every painted row.
        for _ in 0..120 {
            frames.push((
                (1, 0, 1, 256),
                [0, 0, 0, 0].repeat(256),
                DisposeOp::Background,
                BlendOp::Over,
            ));
        }
        let bytes = encode_apng(2, 256, &frames);
        let expected = render(&mut open(&bytes), 120);
        // Disposal work on APNG is budgeted per render and resumable.
        let (raster, exhausted) = render_budgeted(&bytes, 120, 8_000);
        assert_eq!(raster.rgba(), expected.rgba());
        assert!(exhausted > 0);
    }

    fn png_chunk(kind: [u8; 4], data: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(12 + data.len());
        out.extend_from_slice(&u32::try_from(data.len()).unwrap().to_be_bytes());
        out.extend_from_slice(&kind);
        out.extend_from_slice(data);
        out.extend_from_slice(&apng::crc32_chunk(kind, data).to_be_bytes());
        out
    }

    fn adam7_fixture() -> Vec<u8> {
        let zlib_stored = |raw: &[u8]| -> Vec<u8> {
            let mut out = vec![0x78, 0x01, 0x01];
            let len = u16::try_from(raw.len()).unwrap();
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(&(!len).to_le_bytes());
            out.extend_from_slice(raw);
            let (mut s1, mut s2) = (1_u32, 0_u32);
            for &b in raw {
                s1 = (s1 + u32::from(b)) % 65521;
                s2 = (s2 + s1) % 65521;
            }
            out.extend_from_slice(&((s2 << 16) | s1).to_be_bytes());
            out
        };
        let adam7 = |w: u32, h: u32, rgba: &[u8]| -> Vec<u8> {
            const PASSES: [(u32, u32, u32, u32); 7] = [
                (8, 0, 8, 0),
                (8, 4, 8, 0),
                (4, 0, 8, 4),
                (4, 2, 4, 0),
                (2, 0, 4, 2),
                (2, 1, 2, 0),
                (1, 0, 2, 1),
            ];
            let mut raw = Vec::new();
            for (xs, xo, ys, yo) in PASSES {
                let samples = w.saturating_sub(xo).div_ceil(xs);
                let lines = h.saturating_sub(yo).div_ceil(ys);
                if samples == 0 || lines == 0 {
                    continue;
                }
                for line in 0..lines {
                    let y = yo + line * ys;
                    raw.push(0);
                    for s in 0..samples {
                        let x = xo + s * xs;
                        let at = 4 * (y as usize * w as usize + x as usize);
                        raw.extend_from_slice(&rgba[at..at + 4]);
                    }
                }
            }
            raw
        };
        let f0 = [40, 80, 120, 255].repeat(25);
        let f1 = [220, 30, 60, 128].repeat(25);
        let mut bytes = b"\x89PNG\r\n\x1a\n".to_vec();
        bytes.extend_from_slice(&png_chunk(
            *b"IHDR",
            &[0, 0, 0, 5, 0, 0, 0, 5, 8, 6, 0, 0, 1],
        ));
        bytes.extend_from_slice(&png_chunk(*b"acTL", &[0, 0, 0, 2, 0, 0, 0, 0]));
        bytes.extend_from_slice(&png_chunk(
            *b"fcTL",
            &[
                0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 10, 0, 0,
            ],
        ));
        bytes.extend_from_slice(&png_chunk(*b"IDAT", &zlib_stored(&adam7(5, 5, &f0))));
        bytes.extend_from_slice(&png_chunk(
            *b"fcTL",
            &[
                0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 10, 0, 1,
            ],
        ));
        let mut fdat = 2_u32.to_be_bytes().to_vec();
        fdat.extend_from_slice(&zlib_stored(&adam7(5, 5, &f1)));
        bytes.extend_from_slice(&png_chunk(*b"fdAT", &fdat));
        bytes.extend_from_slice(&png_chunk(*b"IEND", &[]));
        bytes
    }

    /// A frame packed with empty `fdAT` chunks still polls cancellation
    /// inside `FrameReader` before producing its first row.
    #[test]
    fn empty_fdat_chunks_poll_cancellation() {
        let mut bytes = b"\x89PNG\r\n\x1a\n".to_vec();
        bytes.extend_from_slice(&png_chunk(
            *b"IHDR",
            &[0, 0, 0, 1, 0, 0, 0, 1, 8, 6, 0, 0, 0],
        ));
        bytes.extend_from_slice(&png_chunk(*b"acTL", &[0, 0, 0, 1, 0, 0, 0, 0]));
        bytes.extend_from_slice(&png_chunk(*b"IDAT", &[0]));
        bytes.extend_from_slice(&png_chunk(
            *b"fcTL",
            &[
                0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 10, 0, 0,
            ],
        ));
        for seq in 1..=200_u32 {
            bytes.extend_from_slice(&png_chunk(*b"fdAT", &seq.to_be_bytes()));
        }
        bytes.extend_from_slice(&png_chunk(*b"IEND", &[]));

        let mut anim = open(&bytes);
        anim.canvas = vec![0; 4];
        anim.dirty = Dirty::new(1);
        anim.held = Held::Part {
            frame: 0,
            rows: 0,
            covered: 0,
        };
        let stop = std::sync::atomic::AtomicBool::new(true);
        assert_eq!(anim.paint(0, Cancel::new(&stop)), Err(Refusal::Cancelled));
    }

    /// A permanent paint failure on a restoring overlay must not poison a
    /// subsequent seek to a later frame that skips that restoring frame.
    #[test]
    fn failed_restoring_overlay_does_not_poison_later_seek() {
        let frames = vec![
            (
                (0, 0, 4, 4),
                [10, 20, 30, 255].repeat(16),
                DisposeOp::None,
                BlendOp::Source,
            ),
            (
                (1, 1, 2, 2),
                [99, 99, 99, 255].repeat(4),
                DisposeOp::Previous,
                BlendOp::Over,
            ),
            (
                (0, 0, 2, 2),
                [200, 100, 50, 255].repeat(4),
                DisposeOp::None,
                BlendOp::Source,
            ),
        ];
        let mut bytes = encode_apng(4, 4, &frames);
        // Corrupt the first `fdAT` (frame 1, restoring) CRC.
        let pos = bytes.windows(4).position(|w| w == b"fdAT").unwrap();
        let len = u32::from_be_bytes(bytes[pos - 4..pos].try_into().unwrap()) as usize;
        bytes[pos + 4 + len] ^= 0xFF;

        let direct = render(&mut open(&bytes), 2);
        let mut anim = open(&bytes);
        let cue1 = anim.timeline().cue(1).unwrap();
        let bound = Extent::new(4, 4).unwrap();
        assert_eq!(
            anim.render(cue1, bound, Cancel::never()).unwrap_err(),
            Refusal::Invalid
        );
        assert_eq!(anim.held, Held::Nothing);
        assert_eq!(render(&mut anim, 2).rgba(), direct.rgba());

        // Same when frame 0 clears the whole canvas, making corrupt restoring
        // frame 1 fresh before target frame 2: direct seek and post-error seek
        // both skip frame 1 and succeed.
        let fresh_frames = vec![
            (
                (0, 0, 4, 4),
                [10, 20, 30, 255].repeat(16),
                DisposeOp::Background,
                BlendOp::Source,
            ),
            (
                (1, 1, 2, 2),
                [99, 99, 99, 255].repeat(4),
                DisposeOp::Previous,
                BlendOp::Over,
            ),
            (
                (0, 0, 2, 2),
                [200, 100, 50, 255].repeat(4),
                DisposeOp::None,
                BlendOp::Over,
            ),
        ];
        let mut fresh_bytes = encode_apng(4, 4, &fresh_frames);
        let pos = fresh_bytes.windows(4).position(|w| w == b"fdAT").unwrap();
        let len = u32::from_be_bytes(fresh_bytes[pos - 4..pos].try_into().unwrap()) as usize;
        fresh_bytes[pos + 4 + len] ^= 0xFF;

        let direct = render(&mut open(&fresh_bytes), 2);
        let mut anim = open(&fresh_bytes);
        assert_eq!(
            anim.render(anim.timeline().cue(1).unwrap(), bound, Cancel::never())
                .unwrap_err(),
            Refusal::Invalid
        );
        assert_eq!(render(&mut anim, 2).rgba(), direct.rgba());
    }

    /// Highly compressible translucent frames charge decoding and trials
    /// against the per-render work budget, refusing as `Exhausted` and
    /// resuming to exact pixels under `Cancel::never()`.
    #[test]
    fn apng_decode_and_trials_are_budgeted_and_resumable() {
        // 80 frames of 128 x 128 translucent pixels: tiny compressed stream,
        // ~1.3M pixels per pass (plus trials on cold seek).
        let mut frames = vec![(
            (0, 0, 128, 128),
            [10, 20, 30, 255].repeat(128 * 128),
            DisposeOp::None,
            BlendOp::Source,
        )];
        let transparent = vec![0_u8; 4 * 128 * 128];
        for _ in 1..80 {
            frames.push((
                (0, 0, 128, 128),
                transparent.clone(),
                DisposeOp::None,
                BlendOp::Over,
            ));
        }
        let bytes = encode_apng(128, 128, &frames);
        let expected = render(&mut open(&bytes), 79);
        // Budget fits ~3 full frames per render (decode + verify), forcing
        // exhaustion across both cold-seek trials and forward replay.
        let (raster, exhausted) = render_budgeted(&bytes, 79, 400_000);
        assert_eq!(raster.rgba(), expected.rgba());
        assert!(exhausted >= 10, "{exhausted}");

        // Tighter budget (< one frame's row pixels) stops mid-frame inside `PaintRows`.
        let mut mid = open(&bytes);
        mid.budget = 4_000;
        let cue0 = mid.timeline().cue(0).unwrap();
        let bound = Extent::new(128, 128).unwrap();
        assert_eq!(
            mid.render(cue0, bound, Cancel::never()).unwrap_err(),
            Refusal::Exhausted
        );
        assert!(matches!(mid.held, Held::Part { rows, .. } if rows > 0 && rows < 128));
    }

    /// Bounded checkpoints accelerate backward scrubbing on translucent APNGs
    /// and remain valid after a permanent decode error on a later frame.
    #[test]
    fn apng_checkpoints_accelerate_backward_scrub_and_survive_later_error() {
        let mut frames = vec![(
            (0, 0, 8, 8),
            [20, 40, 60, 255].repeat(64),
            DisposeOp::None,
            BlendOp::Source,
        )];
        for i in 1..64_u8 {
            let dispose = match i % 11 {
                5 => DisposeOp::Previous,
                9 => DisposeOp::Background,
                _ => DisposeOp::None,
            };
            let rect = if dispose == DisposeOp::Background {
                (0, 0, 4, 4)
            } else {
                (0, 0, 8, 8)
            };
            let len = (rect.2 * rect.3) as usize;
            frames.push((
                rect,
                [i.wrapping_mul(3), 100, 180, 96].repeat(len),
                dispose,
                BlendOp::Over,
            ));
        }
        let bytes = encode_apng(8, 8, &frames);
        let mut oracle = open(&bytes);
        let expected: Vec<Vec<u8>> = (0..64)
            .map(|i| render(&mut oracle, i).into_rgba())
            .collect();

        let mut anim = open(&bytes);
        let _ = render(&mut anim, 63);
        assert!(!anim.checkpoints.is_empty());
        let before = anim.work.draws;
        for i in (0..64_u32).rev() {
            assert_eq!(render(&mut anim, i).into_rgba(), expected[i as usize]);
        }
        let scrub_draws = anim.work.draws - before;
        assert!(scrub_draws < 450, "{scrub_draws} APNG scrub draws");
        assert!(anim.work.checkpoints_loaded > 0);

        // Corrupt the last frame (12) of a 13-frame APNG: failing on 12 resets
        // `Held::Nothing`, while checkpoint 8 remains usable for frame 11.
        let mut short_bytes = encode_apng(8, 8, &frames[..13]);
        let last_fdat = short_bytes.windows(4).rposition(|w| w == b"fdAT").unwrap();
        let len =
            u32::from_be_bytes(short_bytes[last_fdat - 4..last_fdat].try_into().unwrap()) as usize;
        short_bytes[last_fdat + 4 + len] ^= 0xFF;

        let mut damaged = open(&short_bytes);
        let exp11 = render(&mut damaged, 11).into_rgba();
        assert_eq!(damaged.checkpoints.len(), 1);
        // Frame 5 is restoring and skipped, so the 8th non-restoring draw is frame 8
        // and the checkpoint is captured beneath frame 9.
        assert_eq!(damaged.checkpoints[0].frame, 9);
        let whole = Extent::new(8, 8).unwrap();
        assert_eq!(
            damaged
                .render(damaged.timeline().cue(12).unwrap(), whole, Cancel::never())
                .unwrap_err(),
            Refusal::Invalid
        );
        assert_eq!(damaged.held, Held::Nothing);
        let draws_before = damaged.work.draws;
        assert_eq!(render(&mut damaged, 11).into_rgba(), exp11);
        // Loads checkpoint 9 and draws frames 9..=11 (3 draws, skipping 0..9).
        assert_eq!(damaged.work.draws - draws_before, 3);
        assert_eq!(damaged.work.checkpoints_loaded, 1);
    }

    /// A checkpoint at frame 8 must not suppress untested cover trials above
    /// it when `Held::Nothing` follows a corrupt frame 8.
    #[test]
    fn corrupt_frame_after_checkpoint_still_allows_opaque_trial_beyond_it() {
        let mut frames = vec![(
            (0, 0, 8, 8),
            [10, 20, 30, 255].repeat(64),
            DisposeOp::None,
            BlendOp::Source,
        )];
        for i in 1..9_u8 {
            frames.push((
                (0, 0, 8, 8),
                [i * 10, 50, 90, 128].repeat(64),
                DisposeOp::None,
                BlendOp::Over,
            ));
        }
        // Frame 9 is opaque whole-canvas BlendOp::Over (starts Cover::Untested).
        frames.push((
            (0, 0, 8, 8),
            [200, 150, 100, 255].repeat(64),
            DisposeOp::None,
            BlendOp::Over,
        ));
        let mut bytes = encode_apng(8, 8, &frames);
        // Corrupt frame 8 (the second-to-last fdAT; frame 0 is IDAT, 1..=9 are fdATs).
        let fdats: Vec<usize> = bytes
            .windows(4)
            .enumerate()
            .filter_map(|(i, w)| (w == b"fdAT").then_some(i))
            .collect();
        let pos8 = fdats[7];
        let len8 = u32::from_be_bytes(bytes[pos8 - 4..pos8].try_into().unwrap()) as usize;
        bytes[pos8 + 4 + len8] ^= 0xFF;

        let cold = render(&mut open(&bytes), 9).into_rgba();
        let mut anim = open(&bytes);
        for i in 0..8 {
            let _ = render(&mut anim, i);
        }
        let whole = Extent::new(8, 8).unwrap();
        assert_eq!(
            anim.render(anim.timeline().cue(8).unwrap(), whole, Cancel::never())
                .unwrap_err(),
            Refusal::Invalid
        );
        assert_eq!(anim.held, Held::Nothing);
        assert_eq!(anim.checkpoints.len(), 1);
        assert_eq!(anim.checkpoints[0].frame, 8);
        // Trial on untested frame 9 discovers Cover::Covers and succeeds past corrupt frame 8.
        assert_eq!(render(&mut anim, 9).into_rgba(), cold);
        assert_eq!(anim.cover[9], Cover::Covers);
    }

    /// APNG `render_into` reuses caller pixel buffers, downscaling sums, and
    /// the 64 KiB rolling verify window across frames, preserving buffer
    /// capacity across a permanent frame decode error.
    #[test]
    fn apng_render_into_reuses_output_and_scratch_buffers() {
        let frames: Vec<ApngFrame> = (0..5_u8)
            .map(|i| {
                (
                    (0, 0, 16, 16),
                    [i * 40, 90, 180, if i == 0 { 255 } else { 140 }].repeat(256),
                    DisposeOp::None,
                    if i == 0 {
                        BlendOp::Source
                    } else {
                        BlendOp::Over
                    },
                )
            })
            .collect();
        let bytes = encode_apng(16, 16, &frames);
        let fitted = Extent::new(6, 6).unwrap();

        let mut anim = open(&bytes);
        let mut oracle = open(&bytes);
        let mut buf = Vec::with_capacity(16 * 16 * 4);
        let ptr = buf.as_ptr();
        let mut sums_ptr = None;
        for i in 0..5 {
            let cue = anim.timeline().cue(i).unwrap();
            let got = anim
                .render_into(cue, fitted, &mut buf, Cancel::never())
                .unwrap();
            let want = oracle.render(cue, fitted, Cancel::never()).unwrap();
            assert_eq!(got.rgba(), want.rgba());
            assert_eq!(got.rgba().as_ptr(), ptr);
            let cur_sums = anim.sums.as_ptr();
            if let Some(prev) = sums_ptr {
                assert_eq!(cur_sums, prev);
            } else {
                sums_ptr = Some(cur_sums);
            }
            buf = got.into_rgba();
        }

        // Permanent frame error preserves `buf` allocation for a later valid render.
        let mut damaged_bytes = bytes;
        let last_fdat = damaged_bytes
            .windows(4)
            .rposition(|w| w == b"fdAT")
            .unwrap();
        let len = u32::from_be_bytes(damaged_bytes[last_fdat - 4..last_fdat].try_into().unwrap())
            as usize;
        damaged_bytes[last_fdat + 4 + len] ^= 0xFF;
        let mut damaged = open(&damaged_bytes);
        assert_eq!(
            damaged
                .render_into(
                    damaged.timeline().cue(4).unwrap(),
                    fitted,
                    &mut buf,
                    Cancel::never()
                )
                .unwrap_err(),
            Refusal::Invalid
        );
        assert_eq!(buf.as_ptr(), ptr);
        let ok = damaged
            .render_into(
                damaged.timeline().cue(0).unwrap(),
                fitted,
                &mut buf,
                Cancel::never(),
            )
            .unwrap();
        assert_eq!(ok.rgba().as_ptr(), ptr);

        // Switching to linear-light downscaling on a checkerboard APNG avoids
        // darkening (188 vs 128) without recompositing.
        let checker: Vec<u8> = (0..16)
            .flat_map(|i| {
                let v = if ((i / 4) + (i % 4)) % 2 == 0 { 0 } else { 255 };
                [v, v, v, 255]
            })
            .collect();
        let apng_bytes = encode_apng(
            4,
            4,
            &[((0, 0, 4, 4), checker, DisposeOp::None, BlendOp::Source)],
        );
        let mut apng = open(&apng_bytes);
        let cue = apng.timeline().first();
        let one = Extent::new(1, 1).unwrap();
        let mut b = Vec::new();
        let enc = apng
            .render_with_light(cue, one, Light::Encoded, &mut b, Cancel::never())
            .unwrap();
        assert_eq!(enc.rgba(), [128, 128, 128, 255]);
        b = enc.into_rgba();
        let lin = apng
            .render_with_light(cue, one, Light::Linear, &mut b, Cancel::never())
            .unwrap();
        assert_eq!(lin.rgba(), [188, 188, 188, 255]);
        assert_eq!(apng.work.draws, 1);
    }

    /// Adam7 interlaced `BlendOp::Over` frames survive cancellation at
    /// every poll without double-blending any pass row.
    #[test]
    fn adam7_cancelling_at_any_poll_loses_nothing() {
        let bytes = adam7_fixture();
        let expected = render(&mut open(&bytes), 1).into_rgba();
        // Independent check: over([40, 80, 120, 255], [220, 30, 60, 128]).
        assert_eq!(expected, [130, 55, 90, 255].repeat(25));
        let whole = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap();
        let mut probe = open(&bytes);
        let _ = render(&mut probe, 0);
        let _ = trip::take();
        let cue1 = probe.timeline().cue(1).unwrap();
        let _ = probe.render(cue1, whole, Cancel::never()).unwrap();
        let polls = trip::take();
        assert!(polls > 5, "{polls}");
        for after in 0..=polls {
            let mut anim = open(&bytes);
            let _ = render(&mut anim, 0);
            trip::arm(Some(after));
            let out = anim.render(cue1, whole, Cancel::never());
            trip::arm(None);
            if after < polls {
                assert_eq!(out.unwrap_err(), Refusal::Cancelled);
            }
            assert_eq!(
                anim.render(cue1, whole, Cancel::never())
                    .unwrap()
                    .into_rgba(),
                expected
            );
        }
    }

    fn apng_frame(width: u32, height: u32) -> impl Strategy<Value = ApngFrame> {
        let rect = prop_oneof![
            Just((0, 0, width, height)),
            (0..width, 0..height).prop_flat_map(move |(x, y)| {
                (Just(x), Just(y), 1..=(width - x), 1..=(height - y))
            }),
        ];
        let dispose = prop_oneof![
            Just(DisposeOp::None),
            Just(DisposeOp::Background),
            Just(DisposeOp::Previous),
        ];
        let blend = prop_oneof![Just(BlendOp::Source), Just(BlendOp::Over)];
        (rect, dispose, blend).prop_flat_map(|((x, y, w, h), dispose, blend)| {
            let len = (4 * w * h) as usize;
            prop::collection::vec(any::<u8>(), len)
                .prop_map(move |pixels| ((x, y, w, h), pixels, dispose, blend))
        })
    }

    fn apng_anim() -> impl Strategy<Value = (u32, u32, Vec<ApngFrame>)> {
        (2..=6_u32, 2..=6_u32).prop_flat_map(|(width, height)| {
            (
                Just(width),
                Just(height),
                prop::collection::vec(apng_frame(width, height), 2..=5),
            )
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        /// Cancel at every poll of an APNG render (including inside
        /// `FrameReader` and between blended rows of `BlendOp::Over`),
        /// from a cold or warm state, then resume and seek elsewhere.
        #[test]
        fn cancelling_at_any_poll_loses_nothing(
            (width, height, frames) in apng_anim(),
            prior in any::<prop::sample::Index>(),
            target in any::<prop::sample::Index>(),
            warm in any::<bool>(),
        ) {
            let bytes = encode_apng(width, height, &frames);
            let count = frames.len();
            let mut fresh = open(&bytes);
            let expected: Vec<Vec<u8>> = (0..count)
                .map(|at| render(&mut fresh, u32::try_from(at).unwrap()).into_rgba())
                .collect();
            let (prior, target) = (prior.index(count), target.index(count));
            let prepare = || {
                let mut animation = open(&bytes);
                if warm {
                    let _ = render(&mut animation, u32::try_from(prior).unwrap());
                }
                animation
            };
            let cue = |animation: &Animation, at: usize| {
                animation.timeline().cue(u32::try_from(at).unwrap()).unwrap()
            };
            let whole = Extent::new(Extent::MAX_AXIS, Extent::MAX_AXIS).unwrap();
            let mut probe = prepare();
            let _ = trip::take();
            let _ = probe.render(cue(&probe, target), whole, Cancel::never()).unwrap();
            let polls = trip::take();
            for after in 0..=polls {
                let mut animation = prepare();
                trip::arm(Some(after));
                let outcome = animation.render(cue(&animation, target), whole, Cancel::never());
                trip::arm(None);
                if after < polls {
                    prop_assert_eq!(outcome.unwrap_err(), Refusal::Cancelled);
                }
                let again = animation.render(cue(&animation, target), whole, Cancel::never());
                prop_assert_eq!(again.unwrap().into_rgba(), expected[target].clone());
                let other = (target + 1) % count;
                let elsewhere = animation.render(cue(&animation, other), whole, Cancel::never());
                prop_assert_eq!(elsewhere.unwrap().into_rgba(), expected[other].clone());
            }
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// For screen axes in `1..=4096` and arbitrary `u32` rectangle fields,
    /// `Rect::clip` never overflows, always yields a rectangle contained
    /// inside `screen`, is idempotent, and leaves in-bounds rectangles intact.
    #[kani::proof]
    fn rect_clip_stays_within_screen() {
        let sw: u32 = kani::any();
        let sh: u32 = kani::any();
        kani::assume((1..=4_096).contains(&sw) && (1..=4_096).contains(&sh));
        let screen = NaturalSize::new(sw, sh).unwrap();
        let rect = Rect {
            left: kani::any(),
            top: kani::any(),
            width: kani::any(),
            height: kani::any(),
        };
        let clipped = rect.clip(screen);
        assert!(clipped.left <= sw);
        assert!(clipped.top <= sh);
        assert!(clipped.width <= sw - clipped.left);
        assert!(clipped.height <= sh - clipped.top);
        assert_eq!(clipped.clip(screen), clipped);
        if rect.left <= sw
            && rect.top <= sh
            && rect.width <= sw - rect.left
            && rect.height <= sh - rect.top
        {
            assert_eq!(clipped, rect);
        }
    }

    /// Over `H = 4` rows and arbitrary `u32` row/column coordinates,
    /// `Dirty::mark` ignores empty/reversed or out-of-range spans and computes
    /// the exact tight per-row and vertical hulls, leaving untouched rows empty.
    #[kani::proof]
    #[kani::unwind(6)]
    fn dirty_mark_hull_invariants() {
        const H: u32 = 4;
        let mut dirty = Dirty::new(H);

        let y1: u32 = kani::any();
        let f1: u32 = kani::any();
        let t1: u32 = kani::any();
        dirty.mark(y1, f1, t1);

        let y2: u32 = kani::any();
        let f2: u32 = kani::any();
        let t2: u32 = kani::any();
        dirty.mark(y2, f2, t2);

        let v1 = y1 < H && f1 < t1;
        let v2 = y2 < H && f2 < t2;

        // Compute exact expected vertical range independently.
        let expected_rows = match (v1, v2) {
            (false, false) => (0, 0),
            (true, false) => (y1, y1 + 1),
            (false, true) => (y2, y2 + 1),
            (true, true) => (y1.min(y2), y1.max(y2) + 1),
        };
        assert_eq!(dirty.rows, expected_rows);

        // Compute exact expected hull for every row, including untouched ones.
        for y in 0..H {
            let m1 = v1 && y1 == y;
            let m2 = v2 && y2 == y;
            let expected = match (m1, m2) {
                (false, false) => (0, 0),
                (true, false) => (f1, t1),
                (false, true) => (f2, t2),
                (true, true) => (f1.min(f2), t1.max(t2)),
            };
            assert_eq!(dirty.hulls[y as usize], expected);
        }
    }

    /// On a `1x3` canvas with two full-width row marks and an arbitrary
    /// vertical clip, `Dirty::clear` stops at the exact requested cancellation
    /// poll boundary with partial progress and sound remaining hulls intact,
    /// then completes the clear cleanly on resume.
    #[kani::proof]
    #[kani::unwind(6)]
    fn dirty_multi_row_resumable_clear() {
        const W: u32 = 1;
        const H: u32 = 3;
        let mut canvas = [0_u8; (W * H * 4) as usize];
        let mut dirty = Dirty::new(H);

        for _ in 0..2 {
            let y: u32 = kani::any();
            kani::assume(y < H);
            dirty.mark(y, 0, 1);
            let off = 4 * y as usize;
            canvas[off] = 1;
            canvas[off + 3] = 255;
        }
        let before = canvas;
        let initial_rows = dirty.rows;

        let top: u32 = kani::any();
        let height: u32 = kani::any();
        kani::assume(top <= H && height <= H - top);
        let clip = Rect {
            left: 0,
            top,
            width: 1,
            height,
        };

        let visit_top = clip.top.max(initial_rows.0);
        let visit_bottom = (clip.top + clip.height).min(initial_rows.1);
        let visit_count = visit_bottom.saturating_sub(visit_top);

        let stop_at: u8 = kani::any();
        kani::assume(stop_at <= 3);
        let mut polls = 0_u32;
        let mut cancelled = false;
        let first = dirty.clear(&mut canvas, W, clip, |work| {
            assert!(work >= 1);
            if polls == u32::from(stop_at) {
                cancelled = true;
                return Err(Refusal::Cancelled);
            }
            polls += 1;
            Ok(())
        });

        let should_cancel = u32::from(stop_at) < visit_count;
        assert_eq!(cancelled, should_cancel);
        if should_cancel {
            assert_eq!(first, Err(Refusal::Cancelled));
            assert_eq!(polls, u32::from(stop_at));
        } else {
            assert_eq!(first, Ok(()));
            assert_eq!(polls, visit_count);
        }

        // Verify partial state at the cancellation boundary before resuming.
        for y in 0..H {
            let off = 4 * y as usize;
            let cleared_so_far = y >= visit_top && y < visit_top + polls;
            if cleared_so_far {
                assert_eq!(&canvas[off..off + 4], &[0, 0, 0, 0]);
                let (start, end) = dirty.hulls[y as usize];
                assert!(start >= end);
            } else {
                assert_eq!(&canvas[off..off + 4], &before[off..off + 4]);
            }
            if canvas[off] != 0 || canvas[off + 3] != 0 {
                assert!(y >= dirty.rows.0 && y < dirty.rows.1);
                let (start, end) = dirty.hulls[y as usize];
                assert!(start == 0 && end == 1);
            }
        }

        if cancelled {
            let mut resume_polls = 0_u32;
            let resumed = dirty.clear(&mut canvas, W, clip, |work| {
                assert!(work >= 1);
                resume_polls += 1;
                Ok(())
            });
            assert_eq!(resumed, Ok(()));
            assert_eq!(resume_polls, visit_count);
        }

        for y in 0..H {
            let off = 4 * y as usize;
            let inside = y >= clip.top && y < clip.top + clip.height;
            if inside {
                assert_eq!(&canvas[off..off + 4], &[0, 0, 0, 0]);
            } else {
                assert_eq!(&canvas[off..off + 4], &before[off..off + 4]);
            }
            if canvas[off] != 0 || canvas[off + 3] != 0 {
                assert!(y >= dirty.rows.0 && y < dirty.rows.1);
                let (start, end) = dirty.hulls[y as usize];
                assert!(start == 0 && end == 1);
            }
        }
    }

    /// For all valid canvas pixel counts (`1..=NaturalSize::MAX_PIXELS`) and
    /// restoring areas (`0..=canvas`), `checkpoint_slot_limit` refuses iff base
    /// allocation exceeds `MAX_COMPOSITE_ALLOC` (and refuses zero canvas), caps
    /// slots at `MAX_CHECKPOINTS`, keeps total composite bytes within 64 MiB,
    /// and is maximal.
    #[kani::proof]
    fn checkpoint_slot_limit_respects_64mib_cap() {
        assert_eq!(checkpoint_slot_limit(0, 0), None);
        let canvas: u64 = kani::any();
        let restoring: u64 = kani::any();
        let max_px = u64::from(NaturalSize::MAX_PIXELS);
        kani::assume((1..=max_px).contains(&canvas) && restoring <= canvas);
        let base = 4 * (canvas + restoring);
        match checkpoint_slot_limit(canvas, restoring) {
            None => assert!(base > MAX_COMPOSITE_ALLOC),
            Some(slots) => {
                assert!(base <= MAX_COMPOSITE_ALLOC);
                assert!(slots <= MAX_CHECKPOINTS);
                let frame_bytes = 4 * canvas;
                let total = base + (slots as u64) * frame_bytes;
                assert!(total <= MAX_COMPOSITE_ALLOC);
                if slots < MAX_CHECKPOINTS {
                    assert!(total + frame_bytes > MAX_COMPOSITE_ALLOC);
                }
            }
        }
    }

    /// Verifies `select_eviction_victim` is panic-free and overflow-free across
    /// symbolic `u8` frames/anchors and `u16` cumulative work values: for
    /// single-slot schedules, verifies the forward-only power-of-2 replacement
    /// rule (`frame > cp.frame && cp.work <= gain`); for three-slot sorted
    /// schedules with non-decreasing anchors, matches an independent
    /// post-insertion schedule scorer (exact same-anchor merged gap when a
    /// same-anchor successor exists, tail-of-anchor estimate when only a
    /// different-anchor successor follows, `u64::MAX` at the tail), returning
    /// the global minimum `<= gain` or `None` iff no entry qualifies.
    #[kani::proof]
    #[kani::unwind(6)]
    fn checkpoint_eviction_selects_min_merged_gap() {
        let frame = u32::from(kani::any::<u8>());
        let anchor = u32::from(kani::any::<u8>());
        let work_from_anchor = u64::from(kani::any::<u16>());
        let replay_work = u64::from(kani::any::<u16>());

        // Single-slot schedule (`len == 1`) with an independent full-u8 frame.
        let single = [(
            u32::from(kani::any::<u8>()),
            u32::from(kani::any::<u8>()),
            u64::from(kani::any::<u16>()),
        )];
        let pos1: usize = kani::any();
        kani::assume(pos1 <= 1);
        let rg1 = single
            .get(pos1)
            .filter(|&&(_, ca, _)| ca == anchor)
            .map_or(u64::MAX, |&(_, _, cw)| cw.saturating_sub(work_from_anchor));
        let gain1 = replay_work.min(rg1);
        assert_eq!(
            select_eviction_victim(&single, frame, anchor, work_from_anchor, replay_work, pos1),
            (frame > single[0].0 && single[0].2 <= gain1).then_some(0)
        );

        // Multi-slot schedule (`len == 3`): distinct sorted entries and a fresh
        // candidate frame not already cached.
        let f0: u8 = kani::any();
        let f1: u8 = kani::any();
        let f2: u8 = kani::any();
        kani::assume(f0 < f1 && f1 < f2);
        let entries = [
            (
                u32::from(f0),
                u32::from(kani::any::<u8>()),
                u64::from(kani::any::<u16>()),
            ),
            (
                u32::from(f1),
                u32::from(kani::any::<u8>()),
                u64::from(kani::any::<u16>()),
            ),
            (
                u32::from(f2),
                u32::from(kani::any::<u8>()),
                u64::from(kani::any::<u16>()),
            ),
        ];
        kani::assume(frame != entries[0].0 && frame != entries[1].0 && frame != entries[2].0);
        let pos3 = if frame < entries[0].0 {
            0
        } else if frame < entries[1].0 {
            1
        } else if frame < entries[2].0 {
            2
        } else {
            3
        };
        // Anchors are non-decreasing with frame in `Animation` (each checkpoint's
        // anchor is the latest independent frame at or before it).
        kani::assume(entries[0].1 <= entries[1].1 && entries[1].1 <= entries[2].1);
        if pos3 > 0 {
            kani::assume(entries[pos3 - 1].1 <= anchor);
        }
        if pos3 < 3 {
            kani::assume(anchor <= entries[pos3].1);
        }
        let rg3 = entries
            .get(pos3)
            .filter(|&&(_, ca, _)| ca == anchor)
            .map_or(u64::MAX, |&(_, _, cw)| cw.saturating_sub(work_from_anchor));
        let gain3 = replay_work.min(rg3);

        // Score each candidate eviction `i` independently from the actual
        // post-insertion 3-slot schedule obtained by removing `entries[i]` and
        // inserting `(frame, anchor, work_from_anchor)` in sorted order.
        let score_after_evict = |evict: usize| -> u64 {
            let (cf, ca, cw) = entries[evict];
            let cand = (frame, anchor, work_from_anchor);
            let mut rem = [(0_u32, 0_u32, 0_u64); 2];
            let mut k = 0;
            for (idx, &e) in entries.iter().enumerate() {
                if idx != evict {
                    rem[k] = e;
                    k += 1;
                }
            }
            let after_schedule = if cand.0 < rem[0].0 {
                [cand, rem[0], rem[1]]
            } else if cand.0 < rem[1].0 {
                [rem[0], cand, rem[1]]
            } else {
                [rem[0], rem[1], cand]
            };
            // Find immediate same-anchor predecessor and successor around `cf`.
            let mut prev = 0_u64;
            let mut next_same: Option<u64> = None;
            let mut has_later_any = false;
            for &(ef, ea, ew) in &after_schedule {
                if ef < cf {
                    if ea == ca {
                        prev = ew;
                    }
                } else {
                    has_later_any = true;
                    if next_same.is_none() && ea == ca {
                        next_same = Some(ew);
                    }
                }
            }
            let next = match next_same {
                Some(w) => w,
                None if has_later_any => cw.saturating_add(cw.saturating_sub(prev)),
                None => u64::MAX,
            };
            next.saturating_sub(prev)
        };

        let gaps = [
            score_after_evict(0),
            score_after_evict(1),
            score_after_evict(2),
        ];
        let victim =
            select_eviction_victim(&entries, frame, anchor, work_from_anchor, replay_work, pos3);
        match victim {
            Some(idx) => {
                assert!(idx < 3);
                let g = gaps[idx];
                assert!(g <= gain3 && g <= gaps[0] && g <= gaps[1] && g <= gaps[2]);
            }
            None => {
                assert!(gaps[0] > gain3 && gaps[1] > gain3 && gaps[2] > gain3);
            }
        }
    }
}
