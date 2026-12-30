use std::{num::NonZeroU32, time::Duration};

use kalos_display::{Refusal, Repeat, TimeBase, Timeline};
use proptest::prelude::*;

fn base() -> impl Strategy<Value = TimeBase> {
    prop_oneof![
        Just(1_u32),
        Just(100),
        Just(1000),
        Just(30_000),
        Just(90_000),
        Just(TimeBase::MAX_PER_SECOND),
        1..=TimeBase::MAX_PER_SECOND,
    ]
    .prop_map(|rate| TimeBase::new(rate).unwrap())
}

fn durations() -> impl Strategy<Value = Vec<NonZeroU32>> {
    prop::collection::vec(
        prop_oneof![1..=3_u32, 1..=1_000_u32, 1..=u32::MAX]
            .prop_map(|d| NonZeroU32::new(d).unwrap()),
        1..=24,
    )
}

fn repeat() -> impl Strategy<Value = Repeat> {
    prop_oneof![
        Just(Repeat::Forever),
        (1..=4_u32).prop_map(|plays| Repeat::Plays(NonZeroU32::new(plays).unwrap())),
        Just(Repeat::Plays(NonZeroU32::MAX)),
    ]
}

fn timeline() -> impl Strategy<Value = Timeline> {
    (base(), durations(), repeat())
        .prop_map(|(base, durations, repeat)| Timeline::new(base, durations, repeat).unwrap())
}

const fn nonzero(value: u32) -> NonZeroU32 {
    NonZeroU32::new(value).unwrap()
}

proptest! {
    /// Conversion is a Galois connection: a host waking at `elapsed(k)` sees
    /// tick `k`, and no earlier instant reaches it, at every saturation.
    #[test]
    fn host_conversion_is_exact(base in base(), ticks in any::<u64>(), nanos in -2_000_i64..2_000) {
        let wake = base.elapsed(ticks);
        prop_assert_eq!(base.ticks(wake), ticks);
        let offset = Duration::from_nanos(nanos.unsigned_abs());
        let instant = if nanos < 0 { wake.checked_sub(offset) } else { wake.checked_add(offset) };
        if let Some(instant) = instant {
            prop_assert_eq!(base.ticks(instant) >= ticks, instant >= wake);
        }
    }

    /// Following `wake` from any instant visits every frame of a play in turn.
    #[test]
    fn on_time_wakes_skip_nothing(timeline in timeline(), start in 0..1_000_u64) {
        let base = timeline.base();
        let mut now = base.elapsed(start);
        let mut shown = timeline.frame_at(now);
        for _ in 0..64 {
            let Some(wake) = timeline.wake(now) else { break };
            prop_assert!(wake > now);
            let next = timeline.frame_at(wake);
            prop_assert_ne!(next, shown);
            let expected = shown.next().unwrap_or_else(|| timeline.first());
            prop_assert_eq!(next, expected);
            (now, shown) = (wake, next);
        }
    }

    /// The answer is piecewise constant and changes exactly where announced.
    #[test]
    fn next_change_is_the_least_change(timeline in timeline(), ticks in any::<u64>(), probe in any::<u64>()) {
        let shown = timeline.at(ticks);
        if let Some(change) = timeline.next_change(ticks) {
            prop_assert!(change > ticks);
            prop_assert_ne!(timeline.at(change), shown);
            prop_assert_eq!(timeline.at(change - 1), shown);
            let between = ticks + probe % (change - ticks);
            prop_assert_eq!(timeline.at(between), shown);
        } else {
            let later = ticks.saturating_add(probe);
            prop_assert_eq!(timeline.at(later), shown);
        }
    }

    /// Within a play, time never runs the picture backwards, and every frame
    /// is shown exactly over its span.
    #[test]
    fn frames_hold_their_spans(timeline in timeline(), play in 0..4_u64) {
        let period = timeline.period();
        let Some(offset) = play.checked_mul(period) else { return Ok(()) };
        let mut cue = Some(timeline.first());
        let mut previous_end = 0;
        while let Some(current) = cue {
            let span = timeline.span(current).unwrap();
            prop_assert_eq!(span.start, previous_end);
            prop_assert!(span.end > span.start);
            previous_end = span.end;
            let held = match timeline.repeat() {
                Repeat::Plays(plays) => u64::from(plays.get()) <= play,
                Repeat::Forever => false,
            };
            if !held {
                if let Some(start) = offset.checked_add(span.start) {
                    prop_assert_eq!(timeline.at(start), current);
                }
                if let Some(last) = offset.checked_add(span.end - 1) {
                    prop_assert_eq!(timeline.at(last), current);
                }
            }
            cue = current.next();
        }
        prop_assert_eq!(previous_end, period);
    }

    /// Playback ends on the last frame and holds it for good.
    #[test]
    fn finite_playback_holds_the_last_frame(durations in durations(), plays in 1..=4_u32, after in any::<u32>()) {
        let timeline = Timeline::new(TimeBase::CENTISECONDS, durations, Repeat::Plays(nonzero(plays))).unwrap();
        let end = timeline.period() * u64::from(plays);
        let last = timeline.cue(timeline.frames() - 1).unwrap();
        prop_assert_eq!(timeline.at(end + u64::from(after)), last);
        prop_assert_eq!(timeline.next_change(end + u64::from(after)), None);
        prop_assert_eq!(timeline.at(end - 1), last);
        if timeline.frames() > 1 {
            prop_assert_eq!(timeline.next_change(end - 1), None);
        }
    }
}

#[test]
fn time_bases_are_at_most_nanosecond_ticks() {
    assert_eq!(TimeBase::new(0).unwrap_err(), Refusal::Invalid);
    assert_eq!(
        TimeBase::new(TimeBase::MAX_PER_SECOND + 1).unwrap_err(),
        Refusal::Unsupported
    );
    assert_eq!(TimeBase::new(100), Ok(TimeBase::CENTISECONDS));
}

#[test]
fn empty_and_oversized_timelines_refuse() {
    let none = Timeline::new(TimeBase::CENTISECONDS, [], Repeat::Forever);
    assert_eq!(none.unwrap_err(), Refusal::Invalid);
    let max = Timeline::MAX_FRAMES as usize;
    let full = Timeline::new(
        TimeBase::CENTISECONDS,
        vec![NonZeroU32::MIN; max],
        Repeat::Forever,
    );
    assert_eq!(full.unwrap().frames(), Timeline::MAX_FRAMES);
    let over = Timeline::new(
        TimeBase::CENTISECONDS,
        vec![NonZeroU32::MIN; max + 1],
        Repeat::Forever,
    );
    assert_eq!(over.unwrap_err(), Refusal::Exhausted);
}

#[test]
fn a_single_frame_never_changes() {
    let still = Timeline::new(TimeBase::CENTISECONDS, [nonzero(7)], Repeat::Forever).unwrap();
    for ticks in [0, 6, 7, 8, u64::MAX] {
        assert_eq!(still.at(ticks), still.first());
        assert_eq!(still.next_change(ticks), None);
    }
    assert_eq!(still.wake(Duration::ZERO), None);
}

/// One hour at 30000/1001 frames a second: exact ticks wake on time to the
/// nanosecond, where summing a rounded 33 ms frame drifts by 39.56 seconds.
#[test]
fn exact_ticks_do_not_drift() {
    let base = TimeBase::new(30_000).unwrap();
    let frames = 107_892_u64;
    let wake = base.elapsed(frames * 1001);
    assert_eq!(wake, Duration::new(3599, 996_400_000));
    let summed = Duration::from_millis(33) * u32::try_from(frames).unwrap();
    assert_eq!(
        wake.checked_sub(summed),
        Some(Duration::new(39, 560_400_000))
    );
}

#[test]
fn hosts_sleep_until_the_next_frame() {
    // Delays of 10, 20 and 30 hundredths, played twice.
    let timeline = Timeline::new(
        TimeBase::CENTISECONDS,
        [nonzero(10), nonzero(20), nonzero(30)],
        Repeat::Plays(nonzero(2)),
    )
    .unwrap();
    let ms = Duration::from_millis;
    let expect = [
        (0, 0, Some(100)),
        (99, 0, Some(100)),
        (100, 1, Some(300)),
        (300, 2, Some(600)),
        (600, 0, Some(700)),
        (1150, 2, None),
        (1200, 2, None),
        (9000, 2, None),
    ];
    for (now, frame, wake) in expect {
        assert_eq!(timeline.frame_at(ms(now)).index(), frame, "at {now} ms");
        assert_eq!(timeline.wake(ms(now)), wake.map(ms), "wake after {now} ms");
    }
    // A late wake skips; an on-time one never does.
    assert_eq!(timeline.frame_at(ms(350)).index(), 2);
}

#[test]
fn spans_refuse_cues_of_other_lengths() {
    let three = Timeline::new(TimeBase::CENTISECONDS, [nonzero(1); 3], Repeat::Forever).unwrap();
    let two = Timeline::new(TimeBase::CENTISECONDS, [nonzero(1); 2], Repeat::Forever).unwrap();
    assert_eq!(three.span(two.first()), None);
    assert_eq!(three.span(three.first()), Some(0..1));
    let last = three.cue(2).unwrap();
    assert_eq!(
        (last.next(), last.previous().map(kalos_display::Cue::index)),
        (None, Some(1))
    );
    assert_eq!(three.cue(3), None);
}

#[test]
fn u64_max_limits_and_saturation_are_exact() {
    // TimeBase saturation and exact Galois boundary at u64::MAX.
    for rate in [1_u32, 100, 30_000, TimeBase::MAX_PER_SECOND] {
        let base = TimeBase::new(rate).unwrap();
        let wake = base.elapsed(u64::MAX);
        assert_eq!(base.ticks(wake), u64::MAX);
        assert_eq!(base.ticks(Duration::MAX), u64::MAX);
        if let Some(before) = wake.checked_sub(Duration::from_nanos(1)) {
            assert_eq!(base.ticks(before), u64::MAX - 1);
        }
        if let Some(after) = wake.checked_add(Duration::from_nanos(1)) {
            assert_eq!(base.ticks(after), u64::MAX);
        }
    }

    // Period 3 divides u64::MAX exactly (3 * 6_148_914_691_236_517_205 == u64::MAX).
    let div = Timeline::new(
        TimeBase::new(TimeBase::MAX_PER_SECOND).unwrap(),
        [nonzero(1), nonzero(2)],
        Repeat::Forever,
    )
    .unwrap();
    assert_eq!(div.at(u64::MAX - 3).index(), 0);
    assert_eq!(div.next_change(u64::MAX - 3), Some(u64::MAX - 2));
    assert_eq!(div.at(u64::MAX - 2).index(), 1);
    assert_eq!(div.next_change(u64::MAX - 2), Some(u64::MAX));
    assert_eq!(div.next_change(u64::MAX - 1), Some(u64::MAX));
    assert_eq!(div.at(u64::MAX).index(), 0);
    assert_eq!(div.next_change(u64::MAX), None);
    assert_eq!(div.frame_at(Duration::MAX).index(), 0);
    assert_eq!(div.wake(Duration::MAX), None);

    // Period 4 leaves remainder 3 at u64::MAX, so the last transition is u64::MAX - 1.
    let rem = Timeline::new(
        TimeBase::CENTISECONDS,
        [nonzero(2), nonzero(2)],
        Repeat::Forever,
    )
    .unwrap();
    assert_eq!(rem.at(u64::MAX - 3).index(), 0);
    assert_eq!(rem.next_change(u64::MAX - 3), Some(u64::MAX - 1));
    assert_eq!(rem.at(u64::MAX - 1).index(), 1);
    assert_eq!(rem.next_change(u64::MAX - 1), None);
    assert_eq!(rem.at(u64::MAX).index(), 1);
    assert_eq!(rem.next_change(u64::MAX), None);

    // Repeat::Plays whose total duration overflows u64 never holds within u64::MAX.
    // u64::MAX == (2^32 + 1) * u32::MAX, so frame 0 transitions to frame 1 right at u64::MAX.
    let overflow = Timeline::new(
        TimeBase::CENTISECONDS,
        [NonZeroU32::MAX, NonZeroU32::MAX],
        Repeat::Plays(NonZeroU32::MAX),
    )
    .unwrap();
    assert_eq!(overflow.at(u64::MAX - 1).index(), 0);
    assert_eq!(overflow.next_change(u64::MAX - 1), Some(u64::MAX));
    assert_eq!(overflow.at(u64::MAX).index(), 1);
    assert_eq!(overflow.next_change(u64::MAX), None);
    assert_eq!(overflow.wake(Duration::MAX), None);

    // Repeat::Plays whose total duration equals u64::MAX exactly:
    // 6_700_417 * (641 * u32::MAX) == u64::MAX.
    let exact_end = Timeline::new(
        TimeBase::CENTISECONDS,
        vec![NonZeroU32::MAX; 641],
        Repeat::Plays(nonzero(6_700_417)),
    )
    .unwrap();
    assert_eq!(exact_end.period().checked_mul(6_700_417), Some(u64::MAX));
    let last_start = u64::MAX - u64::from(u32::MAX);
    assert_eq!(exact_end.at(last_start - 1).index(), 639);
    assert_eq!(exact_end.next_change(last_start - 1), Some(last_start));
    assert_eq!(exact_end.at(last_start).index(), 640);
    assert_eq!(exact_end.next_change(last_start), None);
    assert_eq!(exact_end.at(u64::MAX).index(), 640);
    assert_eq!(exact_end.next_change(u64::MAX), None);
}
