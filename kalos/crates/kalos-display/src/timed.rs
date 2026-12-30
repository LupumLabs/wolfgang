//! Clockless timed media: exact presentation time and a pure selection rule.
//!
//! The host owns the clock. It passes the time elapsed since playback began;
//! the library answers which frame is due and when that answer next changes,
//! so the host sleeps until then and is never owed a redraw in between. Frame
//! times are exact integer ticks of the source's time base. The one rounding
//! is a single conversion between ticks and the host's `Duration`, made per
//! query from exact ticks, so it cannot accumulate.

use std::{fmt, num::NonZeroU32, ops::Range, time::Duration};

use crate::Refusal;

const NANOS_PER_SECOND: u64 = 1_000_000_000;

/// Ticks per second of a source's time base: 100 for GIF, a track's timescale
/// for ISO BMFF. At most one tick a nanosecond, so every tick is an instant a
/// `Duration` can name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeBase {
    per_second: NonZeroU32,
}

impl TimeBase {
    pub const CENTISECONDS: Self = Self {
        per_second: NonZeroU32::new(100).unwrap(),
    };

    pub const MAX_PER_SECOND: u32 = 1_000_000_000;

    /// # Errors
    /// Refuses no ticks a second as `Invalid`, and more than
    /// `MAX_PER_SECOND` as `Unsupported`.
    pub const fn new(per_second: u32) -> Result<Self, Refusal> {
        match NonZeroU32::new(per_second) {
            Some(_) if per_second > Self::MAX_PER_SECOND => Err(Refusal::Unsupported),
            Some(per_second) => Ok(Self { per_second }),
            None => Err(Refusal::Invalid),
        }
    }

    #[must_use]
    pub const fn per_second(self) -> u32 {
        self.per_second.get()
    }

    /// Whole ticks within `elapsed`, rounded down; saturates at `u64::MAX`,
    /// 584 years at `MAX_PER_SECOND`, after which every answer stands still.
    #[must_use]
    pub fn ticks(self, elapsed: Duration) -> u64 {
        let rate = u128::from(self.per_second.get());
        let whole = u128::from(elapsed.as_secs()) * rate;
        let part = u128::from(elapsed.subsec_nanos()) * rate / u128::from(NANOS_PER_SECOND);
        u64::try_from(whole + part).unwrap_or(u64::MAX)
    }

    /// The least `Duration` whose `ticks` reach `ticks`: rounded up to the
    /// nanosecond. For every `d`, `ticks(d) >= k` exactly when
    /// `d >= elapsed(k)`, and `ticks(elapsed(k)) == k`, since a tick is at
    /// least a nanosecond; a host waking at `elapsed(k)` sees tick `k`.
    #[must_use]
    pub fn elapsed(self, ticks: u64) -> Duration {
        let rate = u64::from(self.per_second.get());
        // `ticks % rate < rate <= u32::MAX`, so the product fits in `u64`;
        // seconds reach `u64::MAX` only at one tick a second, with no rest.
        let nanos = (ticks % rate * NANOS_PER_SECOND).div_ceil(rate);
        Duration::from_secs(ticks / rate).saturating_add(Duration::from_nanos(nanos))
    }
}

/// How often the frames play before the last one is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repeat {
    Forever,
    /// Total plays, the first included.
    Plays(NonZeroU32),
}

/// Frames with positive durations, played from tick zero in order.
///
/// Starts strictly increase, so every instant shows exactly one frame and no
/// two frames share a start.
///
/// ```
/// use std::num::NonZeroU32;
/// use std::time::Duration;
///
/// use kalos_display::{Repeat, TimeBase, Timeline};
///
/// let durations = [10, 20].map(|ticks| NonZeroU32::new(ticks).unwrap());
/// let timeline = Timeline::new(TimeBase::CENTISECONDS, durations, Repeat::Forever)?;
/// assert_eq!(timeline.frame_at(Duration::from_millis(50)).index(), 0);
/// assert_eq!(timeline.wake(Duration::from_millis(50)), Some(Duration::from_millis(100)));
/// assert_eq!(timeline.frame_at(Duration::from_millis(100)).index(), 1);
/// # Ok::<(), kalos_display::Refusal>(())
/// ```
#[derive(Clone, PartialEq, Eq)]
pub struct Timeline {
    base: TimeBase,
    /// `ends[i]` is the tick at which frame `i` gives way within one play.
    ends: Box<[u64]>,
    /// `ends.len()`, from 1 to `MAX_FRAMES`.
    frames: u32,
    repeat: Repeat,
    /// The tick from which the last frame is held, if playback ends.
    held_from: Option<u64>,
}

impl Timeline {
    /// One `u64` of index per frame.
    pub const MAX_FRAMES: u32 = 1 << 16;

    /// # Errors
    /// Refuses no frames as `Invalid` and more than `MAX_FRAMES` as
    /// `Exhausted`.
    pub fn new(
        base: TimeBase,
        durations: impl IntoIterator<Item = NonZeroU32>,
        repeat: Repeat,
    ) -> Result<Self, Refusal> {
        let mut ends = Vec::new();
        let mut end = 0_u64;
        for duration in durations {
            if ends.len() == Self::MAX_FRAMES as usize {
                return Err(Refusal::Exhausted);
            }
            // At most 2^16 durations below 2^32: no overflow.
            end += u64::from(duration.get());
            ends.push(end);
        }
        if ends.is_empty() {
            return Err(Refusal::Invalid);
        }
        let frames = u32::try_from(ends.len()).map_err(|_| Refusal::Exhausted)?;
        let held_from = match repeat {
            // Past `u64::MAX` ticks the end is never reached.
            Repeat::Plays(plays) => end.checked_mul(u64::from(plays.get())),
            Repeat::Forever => None,
        };
        Ok(Self {
            base,
            ends: ends.into_boxed_slice(),
            frames,
            repeat,
            held_from,
        })
    }

    #[must_use]
    pub const fn base(&self) -> TimeBase {
        self.base
    }

    #[must_use]
    pub const fn repeat(&self) -> Repeat {
        self.repeat
    }

    /// Nonzero.
    #[must_use]
    pub const fn frames(&self) -> u32 {
        self.frames
    }

    /// Ticks in one play.
    #[must_use]
    pub fn period(&self) -> u64 {
        self.ends[self.ends.len() - 1]
    }

    #[must_use]
    pub const fn first(&self) -> Cue {
        Cue {
            frames: self.frames,
            index: 0,
        }
    }

    /// `None` unless `index` (0-based) is a frame of this timeline.
    #[must_use]
    pub const fn cue(&self, index: u32) -> Option<Cue> {
        if index < self.frames {
            Some(Cue {
                frames: self.frames,
                index,
            })
        } else {
            None
        }
    }

    /// The ticks within one play during which `cue` is shown; `None` for a cue
    /// minted by a timeline of another length.
    #[must_use]
    pub fn span(&self, cue: Cue) -> Option<Range<u64>> {
        if cue.frames != self.frames {
            return None;
        }
        let end = self.ends[cue.index as usize];
        let start = cue
            .index
            .checked_sub(1)
            .map_or(0, |previous| self.ends[previous as usize]);
        Some(start..end)
    }

    /// The frame due `ticks` after playback began: within a play, the last
    /// whose start has passed; once every play has ended, the last frame.
    #[must_use]
    pub fn at(&self, ticks: u64) -> Cue {
        let index = if self.held_from.is_some_and(|held| ticks >= held) {
            self.frames() - 1
        } else {
            let within = ticks % self.period();
            // Frames that ended by `within`; the last end is the period, so
            // this is the index of the frame shown, below `frames`.
            let ended = self.ends.partition_point(|&end| end <= within);
            u32::try_from(ended).unwrap_or(self.frames - 1)
        };
        Cue {
            frames: self.frames,
            index,
        }
    }

    /// The least tick after `ticks` at which `at` differs, if any: `None` for
    /// a single frame and once the last frame is held for good.
    #[must_use]
    pub fn next_change(&self, ticks: u64) -> Option<u64> {
        if self.frames() == 1 || self.held_from.is_some_and(|held| ticks >= held) {
            return None;
        }
        let period = self.period();
        let shown = self.at(ticks).index as usize;
        let boundary = (ticks - ticks % period).checked_add(self.ends[shown])?;
        // The final play's last frame gives way to itself.
        (Some(boundary) != self.held_from).then_some(boundary)
    }

    /// `at` for a host's elapsed time.
    #[must_use]
    pub fn frame_at(&self, elapsed: Duration) -> Cue {
        self.at(self.base.ticks(elapsed))
    }

    /// When the host should next wake, as elapsed time since playback began,
    /// if the frame ever changes again. Waking then shows the next frame;
    /// skips come only from waking late.
    #[must_use]
    pub fn wake(&self, elapsed: Duration) -> Option<Duration> {
        self.next_change(self.base.ticks(elapsed))
            .map(|ticks| self.base.elapsed(ticks))
    }
}

impl fmt::Debug for Timeline {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Timeline")
            .field("base", &self.base)
            .field("frames", &self.frames())
            .field("period", &self.period())
            .field("repeat", &self.repeat)
            .finish_non_exhaustive()
    }
}

/// A frame within its timeline. Only a `Timeline` mints one.
///
/// Like `Page`, it proves range, not source identity; the host correlates
/// sources.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Cue {
    frames: u32,
    index: u32,
}

impl Cue {
    /// 0-based.
    #[must_use]
    pub const fn index(self) -> u32 {
        self.index
    }

    /// Frames in its timeline.
    #[must_use]
    pub const fn frames(self) -> u32 {
        self.frames
    }

    /// `None` at the last frame: a no-op that must not restart rendering.
    #[must_use]
    pub const fn next(self) -> Option<Self> {
        if self.index + 1 < self.frames {
            Some(Self {
                frames: self.frames,
                index: self.index + 1,
            })
        } else {
            None
        }
    }

    /// `None` at the first frame: a no-op that must not restart rendering.
    #[must_use]
    pub const fn previous(self) -> Option<Self> {
        match self.index.checked_sub(1) {
            Some(index) => Some(Self {
                frames: self.frames,
                index,
            }),
            None => None,
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// `Cue::next` and `Cue::previous` are exact inverses and never escape `0..frames`.
    #[kani::proof]
    fn cue_navigation_invariants() {
        let frames: u32 = kani::any();
        let index: u32 = kani::any();
        kani::assume((1..=Timeline::MAX_FRAMES).contains(&frames) && index < frames);
        let cue = Cue { frames, index };
        match cue.next() {
            Some(next) => {
                assert_eq!(next.index(), index + 1);
                assert!(next.index() < frames);
                assert_eq!(next.previous(), Some(cue));
            }
            None => assert_eq!(index + 1, frames),
        }
        match cue.previous() {
            Some(prev) => {
                assert_eq!(prev.index() + 1, index);
                assert_eq!(prev.next(), Some(cue));
            }
            None => assert_eq!(index, 0),
        }
    }

    /// `TimeBase::new` admits exactly `1..=MAX_PER_SECOND` with exact refusal kinds.
    #[kani::proof]
    fn timebase_admission_bounds() {
        let rate: u32 = kani::any();
        match TimeBase::new(rate) {
            Ok(base) => {
                assert!(rate >= 1 && rate <= TimeBase::MAX_PER_SECOND);
                assert_eq!(base.per_second(), rate);
            }
            Err(Refusal::Invalid) => assert_eq!(rate, 0),
            Err(Refusal::Unsupported) => assert!(rate > TimeBase::MAX_PER_SECOND),
            Err(_) => unreachable!(),
        }
    }

    /// Across single-frame (`[16]`) and all 3-frame partitions of a 16-tick
    /// period, both `Repeat::Forever` and `Repeat::Plays(1..=4)`, and arbitrary
    /// `u64` tick queries (`0..=u64::MAX`), `Timeline::at` and
    /// `Timeline::next_change` satisfy the exact least-change and
    /// permanent-hold theorems and `span` partitions `0..16`.
    #[kani::proof]
    #[kani::unwind(6)]
    fn timeline_least_change_and_hold_invariants() {
        const PERIOD: u32 = 16;
        let t: u64 = kani::any();

        // Single-frame timeline: always shows cue 0 and never wakes.
        let forever: bool = kani::any();
        let plays: u32 = kani::any();
        kani::assume((1..=4).contains(&plays));
        let repeat = if forever {
            Repeat::Forever
        } else {
            Repeat::Plays(NonZeroU32::new(plays).unwrap())
        };
        let single = Timeline::new(
            TimeBase::CENTISECONDS,
            [NonZeroU32::new(PERIOD).unwrap()],
            repeat,
        )
        .unwrap();
        assert_eq!(single.span(single.first()), Some(0..u64::from(PERIOD)));
        assert_eq!(single.at(t), single.first());
        assert_eq!(single.next_change(t), None);

        // All 3-frame partitions of a 16-tick period (`0 < e0 < e1 < 16`).
        let e0: u64 = kani::any();
        let e1: u64 = kani::any();
        kani::assume(e0 >= 1 && e1 > e0 && e1 < u64::from(PERIOD));
        let raw = [e0, e1 - e0, u64::from(PERIOD) - e1];
        let held_from = match repeat {
            Repeat::Plays(p) => Some(u64::from(PERIOD) * u64::from(p.get())),
            Repeat::Forever => None,
        };
        let tl = Timeline {
            base: TimeBase::CENTISECONDS,
            ends: Box::from([e0, e1, u64::from(PERIOD)]),
            frames: 3,
            repeat,
            held_from,
        };
        let built = Timeline::new(
            TimeBase::CENTISECONDS,
            raw.map(|d| NonZeroU32::new(u32::try_from(d).unwrap()).unwrap()),
            repeat,
        )
        .unwrap();
        assert_eq!(built.base, tl.base);
        assert_eq!(built.frames, tl.frames);
        assert_eq!(built.repeat, tl.repeat);
        assert_eq!(built.held_from, tl.held_from);
        assert_eq!(built.ends.len(), 3);
        assert_eq!(built.ends[0], tl.ends[0]);
        assert_eq!(built.ends[1], tl.ends[1]);
        assert_eq!(built.ends[2], tl.ends[2]);
        assert_eq!(tl.frames(), 3);
        assert_eq!(tl.period(), u64::from(PERIOD));

        // `span` partitions `0..16` contiguously with exact frame durations.
        let mut cursor = 0_u64;
        for (i, &dur) in raw.iter().enumerate() {
            let cue = tl.cue(u32::try_from(i).unwrap()).unwrap();
            let span = tl.span(cue).unwrap();
            assert_eq!(span.start, cursor);
            assert_eq!(span.end - span.start, dur);
            cursor = span.end;
        }
        assert_eq!(cursor, u64::from(PERIOD));

        let shown = tl.at(t);
        assert!(shown.index() < 3);
        match tl.next_change(t) {
            Some(wake) => {
                assert!(wake > t);
                assert_ne!(tl.at(wake), shown);
                assert_eq!(tl.at(wake - 1), shown);
                let mid: u64 = kani::any();
                if t <= mid && mid < wake {
                    assert_eq!(tl.at(mid), shown);
                }
            }
            None => {
                assert_eq!(shown.index(), 2);
                let later: u64 = kani::any();
                if later >= t {
                    assert_eq!(tl.at(later), shown);
                }
            }
        }
    }

    /// Near `u64::MAX` (`u64::MAX - 255..=u64::MAX`), `Timeline::at` and
    /// `Timeline::next_change` never overflow and satisfy the exact
    /// least-change and saturation-hold invariants for both `Repeat::Forever`
    /// (constant period `[3, 7]`) and an overflowing `Repeat::Plays(u32::MAX)`
    /// (`[u32::MAX, u32::MAX]`, whose `held_from` exceeds `u64::MAX`).
    #[kani::proof]
    #[kani::unwind(5)]
    fn timeline_u64_max_boundary_invariants() {
        let forever: bool = kani::any();
        let tl = if forever {
            let durs = [NonZeroU32::new(3).unwrap(), NonZeroU32::new(7).unwrap()];
            Timeline::new(TimeBase::CENTISECONDS, durs, Repeat::Forever).unwrap()
        } else {
            let max = NonZeroU32::new(u32::MAX).unwrap();
            Timeline::new(TimeBase::CENTISECONDS, [max, max], Repeat::Plays(max)).unwrap()
        };
        assert_eq!(tl.held_from, None);

        let off: u8 = kani::any();
        let t = u64::MAX - u64::from(off);
        let shown = tl.at(t);
        assert!(shown.index() < 2);
        match tl.next_change(t) {
            Some(wake) => {
                assert!(wake > t);
                assert_ne!(tl.at(wake), shown);
                assert_eq!(tl.at(wake - 1), shown);
                let mid_off: u8 = kani::any();
                let mid = u64::MAX - u64::from(mid_off);
                if t <= mid && mid < wake {
                    assert_eq!(tl.at(mid), shown);
                }
            }
            None => {
                let later_off: u8 = kani::any();
                let later = u64::MAX - u64::from(later_off);
                if later >= t {
                    assert_eq!(tl.at(later), shown);
                }
            }
        }
    }
}
