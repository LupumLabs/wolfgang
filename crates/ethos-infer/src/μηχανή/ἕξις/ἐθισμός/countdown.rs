//! RQ35: the production correction countdown by exhaustive evaluation.
//!
//! Every pair of a stored firmness `0x0000..=0x3c00` and a stored extreme
//! lean `0x3667..=0x3c00` (22,027,674 pairs per weight) runs the shipped
//! stored deed, [`ἐθίζειν_τὰ_ἀποκείμενα`], with a mean target and no
//! co-engaged act: one act, one f16 store. No replica of the arithmetic is
//! kept here, so the table cannot drift from production.
//!
//! The hitting time T of the dead zone is computed row by row in increasing
//! lean. Strict descent of the stored lean is asserted first, so every outside
//! successor is a smaller lean of the same row (firmness is asserted unchanged)
//! and T(x) = 1 + T(successor) is the hitting time by induction on the lean.
//! The whole table is then required to equal the report's certificate, read
//! from the tracked copies in `fixtures/` (SHA-256 bound by
//! `proofs/rq35_fixtures.py`).
//!
//! Negative zero firmness is outside the domain: an unlike act stores it as
//! positive zero (numerically unchanged), so `0x8000` is the numeric pair of
//! `0x0000`. Negative leans are probed for sign symmetry on four firmness
//! rows, not swept. Only the correction row of the plant is established here; the like,
//! opposite and mean-to-sign rows rest on the report's order lemmas.
//!
//! The binding holds for the host it runs on (recorded: aarch64, fused
//! binary32 multiply-add, binary16 round-to-nearest-even by hardware).

use core::fmt;

use ethos::ἦθος::{
    ΑΡΙΘΜΟΣ_ΑΡΕΤΩΝ, Ἠθική, ἨθικὴΚατάστασις, ἨθικὸνΦάσμα
};
use half::f16;

use super::super::super::HEXIS_DIM;
use super::super::HabituationCurve;
use super::μεταβολή::προβολή;
use super::ἐθίζειν_τὰ_ἀποκείμενα;

/// The least stored extreme lean, 1639/4096, just above the guard.
const START: u16 = 0x3667;
/// The stored one.
const END: u16 = 0x3c00;
/// Extreme leans per firmness row.
const ROW: usize = (END - START + 1) as usize;
/// Firmness rows, `0x0000..=0x3c00`.
const ROWS: usize = END as usize + 1;
/// The certificate's magic.
const MAGIC: &[u8; 8] = b"RQ35TR01";

const THRESHOLDS_W1: &[u8] = include_bytes!("fixtures/correction_thresholds_w1.bin");
const THRESHOLDS_W2: &[u8] = include_bytes!("fixtures/correction_thresholds_w2.bin");

/// The virtue whose two positions the harness drives; any virtue is the same
/// arithmetic.
const ΑΡΕΤΗ: Ἠθική = Ἠθική::Ἀλήθεια;
/// The mean target of that virtue: the correction act.
const ΜΕΣΟΝ: ἨθικὸνΦάσμα = ἨθικὸνΦάσμα::Ἀλήθεια;

/// A binary16 bit pattern, printed in hex so a failure names the stored pair.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Bits(u16);

impl fmt::Debug for Bits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#06x}", self.0)
    }
}

/// A stored (lean, firmness) pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Pair {
    lean: Bits,
    firmness: Bits,
}

const fn pair(lean: u16, firmness: u16) -> Pair {
    Pair {
        lean: Bits(lean),
        firmness: Bits(firmness),
    }
}

/// Why the sweep or a regression case failed, naming the stored pair.
#[derive(Debug, PartialEq, Eq)]
enum Failure {
    /// The stored lean did not strictly fall, or crossed zero.
    NoDescent { from: Pair, stored: Pair },
    /// An unlike act moved the stored firmness.
    FirmnessMoved { from: Pair, stored: Pair },
    /// The harness's T differs from the certificate's rank.
    Certificate {
        at: Pair,
        computed: u8,
        certified: u8,
    },
    /// T fell as the lean rose.
    LeanOrder { at: Pair },
    /// T fell as the firmness rose.
    FirmnessOrder { at: Pair },
    /// The negative lean did not mirror the positive one.
    Asymmetric {
        at: Pair,
        positive: Pair,
        negative: Pair,
    },
    /// A direct run did not enter the dead zone within the cap.
    NoEntry { from: Pair },
    /// The certificate failed to decode.
    Decode(Malformed),
}

/// Why a certificate failed to decode (report §8.2, `check_certificate.py`).
#[derive(Debug, PartialEq, Eq)]
enum Malformed {
    Magic,
    Weight { expected: u8, found: u8 },
    Truncated { offset: usize },
    Trailing { offset: usize },
    Rank { group: usize, rank: u8 },
    Boundaries { group: usize },
    Order { group: usize },
    FirstGroup,
}

/// One firmness group: the first firmness it covers and, for each rank k, the
/// greatest lean bit pattern of rank at most k.
struct Group {
    first: u16,
    bounds: Vec<u16>,
}

/// A decoded threshold certificate.
struct Certificate {
    groups: Vec<Group>,
}

impl Certificate {
    /// Decodes and validates the run-length table: magic `RQ35TR01`, the
    /// weight denominator, a little-endian group count, then per group a
    /// first firmness, a rank k and k lean boundaries, nondecreasing, ending
    /// at `0x3c00`; groups start at zero and strictly increase.
    fn decode(bytes: &[u8], weight: u8, max_rank: u8) -> Result<Self, Malformed> {
        let take = |offset: usize, length: usize| {
            bytes
                .get(offset..offset + length)
                .ok_or(Malformed::Truncated { offset })
        };
        let word = |offset: usize| take(offset, 2).map(|b| u16::from_le_bytes([b[0], b[1]]));
        if take(0, 8)? != MAGIC {
            return Err(Malformed::Magic);
        }
        let found = take(8, 1)?[0];
        if found != weight {
            return Err(Malformed::Weight {
                expected: weight,
                found,
            });
        }
        let count = usize::from(word(9)?);
        let mut offset = 11;
        let mut groups = Vec::with_capacity(count);
        for group in 0..count {
            let first = word(offset)?;
            let rank = take(offset + 2, 1)?[0];
            offset += 3;
            if rank == 0 || rank > max_rank {
                return Err(Malformed::Rank { group, rank });
            }
            let bounds = (0..usize::from(rank))
                .map(|index| word(offset + 2 * index))
                .collect::<Result<Vec<u16>, Malformed>>()?;
            offset += 2 * usize::from(rank);
            if bounds.windows(2).any(|w| w[0] > w[1])
                || bounds.last() != Some(&END)
                || bounds.iter().any(|&b| !(START - 1..=END).contains(&b))
            {
                return Err(Malformed::Boundaries { group });
            }
            if let Some(previous) = groups.last().map(|g: &Group| g.first)
                && (first <= previous || first > END)
            {
                return Err(Malformed::Order { group });
            }
            groups.push(Group { first, bounds });
        }
        if offset != bytes.len() {
            return Err(Malformed::Trailing { offset });
        }
        if groups.first().map(|g| g.first) != Some(0) {
            return Err(Malformed::FirstGroup);
        }
        Ok(Self { groups })
    }

    /// The certified rank of a positive extreme lean in a group: one plus the
    /// index of the first boundary at or above the lean bits.
    fn rank(group: &Group, lean: u16) -> u8 {
        let index = group.bounds.partition_point(|&b| b < lean);
        u8::try_from(index + 1).unwrap_or(u8::MAX)
    }
}

/// The curve of a weight denominator: the defaults, with the leader at 1/w.
fn καμπύλη(denominator: u8) -> HabituationCurve {
    match denominator {
        1 => HabituationCurve::DEFAULT,
        _ => HabituationCurve::builder()
            .primary_weight(1.0 / f32::from(denominator))
            .build()
            .expect("κυρία καμπύλη"),
    }
}

/// One production deed from a stored pair with a mean target: the shipped
/// stored deed over a hidden state that is zero elsewhere.
fn πρᾶξις(καμπύλη: HabituationCurve, from: Pair) -> Pair {
    let τ = ΑΡΕΤΗ.catalogue_index();
    let mut ἀποκείμενα = [f16::ZERO; HEXIS_DIM];
    ἀποκείμενα[τ] = f16::from_bits(from.lean.0);
    ἀποκείμενα[ΑΡΙΘΜΟΣ_ΑΡΕΤΩΝ + τ] = f16::from_bits(from.firmness.0);
    ἐθίζειν_τὰ_ἀποκείμενα(καμπύλη, &mut ἀποκείμενα, ΜΕΣΟΝ, &[]);
    pair(
        ἀποκείμενα[τ].to_bits(),
        ἀποκείμενα[ΑΡΙΘΜΟΣ_ΑΡΕΤΩΝ + τ].to_bits(),
    )
}

/// Whether the production projection reads a stored lean as the mean.
fn μέσον(καμπύλη: HabituationCurve, lean: u16) -> bool {
    προβολή(f16::from_bits(lean).to_f32(), καμπύλη.dead_zone())
        == ἨθικὴΚατάστασις::Μέσον
}

/// What a complete sweep measured.
#[derive(Debug, PartialEq, Eq)]
struct Sweep {
    pairs: usize,
    max: u8,
    argmax: Pair,
}

/// The exhaustive sweep at one weight: strict descent, unchanged firmness,
/// T by the recurrence, T monotone in lean and in firmness, and T equal to
/// the certificate at every pair.
fn sweep(denominator: u8, max_rank: u8, certificate: &[u8]) -> Result<Sweep, Failure> {
    let καμπύλη = καμπύλη(denominator);
    let certificate =
        Certificate::decode(certificate, denominator, max_rank).map_err(Failure::Decode)?;
    let mut group = 0;
    let mut previous = vec![0_u8; ROW];
    let mut row = vec![0_u8; ROW];
    let mut summary = Sweep {
        pairs: 0,
        max: 0,
        argmax: pair(START, 0),
    };
    for firmness in 0..=END {
        if certificate
            .groups
            .get(group + 1)
            .is_some_and(|g| g.first == firmness)
        {
            group += 1;
        }
        let bounds = &certificate.groups[group];
        for (index, lean) in (START..=END).enumerate() {
            let from = pair(lean, firmness);
            let stored = πρᾶξις(καμπύλη, from);
            if stored.lean.0 >= lean {
                return Err(Failure::NoDescent { from, stored });
            }
            if stored.firmness.0 != firmness {
                return Err(Failure::FirmnessMoved { from, stored });
            }
            let t = if μέσον(καμπύλη, stored.lean.0) {
                1
            } else if stored.lean.0 >= START {
                1 + row[usize::from(stored.lean.0 - START)]
            } else {
                return Err(Failure::NoDescent { from, stored });
            };
            row[index] = t;
            let certified = Certificate::rank(bounds, lean);
            if certified != t {
                return Err(Failure::Certificate {
                    at: from,
                    computed: t,
                    certified,
                });
            }
            if index > 0 && row[index - 1] > t {
                return Err(Failure::LeanOrder { at: from });
            }
            if firmness > 0 && previous[index] > t {
                return Err(Failure::FirmnessOrder { at: from });
            }
            if t > summary.max {
                summary.max = t;
                summary.argmax = from;
            }
            summary.pairs += 1;
        }
        core::mem::swap(&mut previous, &mut row);
    }
    debug_assert_eq!(summary.pairs, ROW * ROWS);
    Ok(summary)
}

/// Sign symmetry on four firmness rows: the negative lean stores the negated
/// positive successor at the same firmness.
fn symmetry(denominator: u8) -> Result<usize, Failure> {
    let καμπύλη = καμπύλη(denominator);
    let mut probes = 0;
    for firmness in [0x0000, 0x10e8, 0x3bff, 0x3c00] {
        for lean in START..=END {
            let positive = πρᾶξις(καμπύλη, pair(lean, firmness));
            let negative = πρᾶξις(καμπύλη, pair(lean | 0x8000, firmness));
            if negative != pair(positive.lean.0 | 0x8000, positive.firmness.0) {
                return Err(Failure::Asymmetric {
                    at: pair(lean, firmness),
                    positive,
                    negative,
                });
            }
            probes += 1;
        }
    }
    Ok(probes)
}

/// A direct run of the deed from a pair, firmness as stored, until the
/// projection reads the mean: the stored leans in order, the start included.
fn τροχιά(καμπύλη: HabituationCurve, from: Pair) -> Result<Vec<u16>, Failure> {
    let mut leans = vec![from.lean.0];
    let mut now = from;
    while !μέσον(καμπύλη, now.lean.0) {
        if leans.len() > 200 {
            return Err(Failure::NoEntry { from });
        }
        now = πρᾶξις(καμπύλη, now);
        leans.push(now.lean.0);
    }
    Ok(leans)
}

/// The certified rank of a stored pair at weight one.
fn certified_w1(at: Pair) -> Result<u8, Failure> {
    let certificate = Certificate::decode(THRESHOLDS_W1, 1, 46).map_err(Failure::Decode)?;
    let group = certificate
        .groups
        .iter()
        .rev()
        .find(|g| g.first <= at.firmness.0)
        .ok_or(Failure::Decode(Malformed::FirstGroup))?;
    Ok(Certificate::rank(group, at.lean.0))
}

/// The binary16 pattern of an exact dyadic.
fn bits(numerator: u16, denominator: u16) -> u16 {
    f16::from_f32(f32::from(numerator) / f32::from(denominator)).to_bits()
}

/// The theorem is bound to this revision: the defaults as stored binary32
/// (report §3.1), and the computed base minus floor, exactly sixteen floors.
#[test]
fn the_constants_are_the_reports() {
    let κ = HabituationCurve::DEFAULT;
    assert_eq!(κ.base_rate().to_bits(), 0x3eae_147b);
    assert_eq!(κ.floor_rate().to_bits(), 0x3ca3_d70a);
    assert_eq!(κ.firmness_gain().to_bits(), 0x3e99_999a);
    assert_eq!(κ.dead_zone().to_bits(), 0x3ecc_cccd);
    assert_eq!((κ.base_rate() - κ.floor_rate()).to_bits(), 0x3ea3_d70a);
    assert_eq!(
        (κ.base_rate() - κ.floor_rate()).to_bits(),
        (16.0 * κ.floor_rate()).to_bits()
    );
    assert_eq!(κ.unlike_firmness_weight().to_bits(), 0.0_f32.to_bits());
    assert_eq!(κ.primary_weight().to_bits(), 1.0_f32.to_bits());
    assert_eq!(καμπύλη(2).primary_weight().to_bits(), 0.5_f32.to_bits());
}

/// The domain's lower edge is the production guard: `0x3666` (819/2048) is
/// the greatest stored mean, `0x3667` (1639/4096) the least stored excess.
#[test]
fn the_domain_starts_at_the_guard() {
    let κ = HabituationCurve::DEFAULT;
    assert!(μέσον(κ, START - 1));
    assert!(!μέσον(κ, START));
    assert!(!μέσον(κ, START | 0x8000));
    assert_eq!(ROW, 1434);
    assert_eq!(ROW * ROWS, 22_027_674);
}

/// Negative zero firmness is not a domain point: the unlike correction act
/// stores it as positive zero, numerically unchanged.
#[test]
fn negative_zero_firmness_stores_positive_zero() {
    let stored = πρᾶξις(HabituationCurve::DEFAULT, pair(0x3b59, 0x8000));
    assert_eq!(stored.firmness, Bits(0x0000));
    assert_eq!(
        stored.lean,
        πρᾶξις(HabituationCurve::DEFAULT, pair(0x3b59, 0)).lean
    );
}

/// Early entry (report §6.4): from 1881/2048 at firmness 0 the deed enters in
/// two, through 1241/2048 to 819/2048, where the rational count K is 3
/// (`Observer.early_entry_trace`).
#[test]
fn early_entry() -> Result<(), Failure> {
    let from = pair(0x3b59, 0x0000);
    assert_eq!(bits(1881, 2048), 0x3b59);
    assert_eq!(
        τροχιά(HabituationCurve::DEFAULT, from)?,
        [0x3b59, bits(1241, 2048), bits(819, 2048)]
    );
    assert_eq!(certified_w1(from)?, 2);
    Ok(())
}

/// Late entry (report §6.4): from 1879/2048 at firmness 157/262144 the deed
/// enters in three, through 1241/2048 and 1639/4096 to 541/2048, where K is 2
/// (`Observer.late_entry_trace`).
#[test]
fn late_entry() -> Result<(), Failure> {
    let from = pair(0x3b57, 0x10e8);
    assert_eq!(f16::from_bits(0x10e8).to_f32(), 157.0 / 262_144.0);
    assert_eq!(
        τροχιά(HabituationCurve::DEFAULT, from)?,
        [0x3b57, bits(1241, 2048), bits(1639, 4096), bits(541, 2048)]
    );
    assert_eq!(certified_w1(from)?, 3);
    Ok(())
}

/// Direct rational storage differs (report §6.5): from 1881/2048 at firmness
/// 1113/16777216 production stores 621/1024 (`0x38da`) and enters in three;
/// rounding the rational successor once would store 1241/2048 and enter in two.
#[test]
fn direct_rational_storage() -> Result<(), Failure> {
    let from = pair(0x3b59, 0x0459);
    assert_eq!(f16::from_bits(0x0459).to_f32(), 1113.0 / 16_777_216.0);
    let τ = τροχιά(HabituationCurve::DEFAULT, from)?;
    assert_eq!(τ[1], 0x38da);
    assert_eq!(τ[1], bits(621, 1024));
    assert_eq!(τ.len() - 1, 3);
    assert_eq!(certified_w1(from)?, 3);
    Ok(())
}

/// The computed rate alone differs (report §6.5): at lean 145/256 and firmness
/// 37/256 storing with the computed rate but no intervening binary32 rounding
/// gives 1639/4096 and T 2; production's lean multiply-add returns the
/// rational result, 819/2048, and enters in one.
#[test]
fn computed_rate_only() -> Result<(), Failure> {
    let from = pair(bits(145, 256), bits(37, 256));
    assert_eq!(from, pair(0x3888, 0x30a0));
    assert_eq!(
        τροχιά(HabituationCurve::DEFAULT, from)?,
        [0x3888, bits(819, 2048)]
    );
    assert_eq!(certified_w1(from)?, 1);
    Ok(())
}

/// The maximum (report §5.5): lean and firmness one need 46 deeds.
#[test]
fn the_maximum_is_forty_six() -> Result<(), Failure> {
    let from = pair(END, END);
    assert_eq!(τροχιά(HabituationCurve::DEFAULT, from)?.len() - 1, 46);
    assert_eq!(certified_w1(from)?, 46);
    Ok(())
}

/// The decoder refuses what the checker refuses.
#[test]
fn the_decoder_refuses_malformed_certificates() {
    let decode = |bytes: &[u8]| Certificate::decode(bytes, 1, 46).map(|_| ());
    assert_eq!(decode(THRESHOLDS_W1), Ok(()));
    assert_eq!(
        Certificate::decode(THRESHOLDS_W1, 2, 92).map(|_| ()),
        Err(Malformed::Weight {
            expected: 2,
            found: 1
        })
    );
    let mut magic = THRESHOLDS_W1.to_vec();
    magic[0] ^= 1;
    assert_eq!(decode(&magic), Err(Malformed::Magic));
    let mut trailing = THRESHOLDS_W1.to_vec();
    trailing.push(0);
    assert_eq!(
        decode(&trailing),
        Err(Malformed::Trailing {
            offset: THRESHOLDS_W1.len()
        })
    );
    assert!(matches!(
        decode(&THRESHOLDS_W1[..THRESHOLDS_W1.len() - 1]),
        Err(Malformed::Truncated { .. })
    ));
    let mut last = THRESHOLDS_W1.to_vec();
    let end = last.len();
    last[end - 2..].copy_from_slice(&0x3bff_u16.to_le_bytes());
    assert!(matches!(decode(&last), Err(Malformed::Boundaries { .. })));
}

/// A certificate that disagrees with production at one pair is named there.
#[test]
fn a_wrong_rank_is_named_by_its_pair() {
    let mut wrong = THRESHOLDS_W1.to_vec();
    // The first group's first boundary (rank 1) lowered by one: the least
    // rank-one lean is now certified rank two.
    let first = u16::from_le_bytes([wrong[14], wrong[15]]);
    wrong[14..16].copy_from_slice(&(first - 1).to_le_bytes());
    assert_eq!(
        sweep(1, 46, &wrong),
        Err(Failure::Certificate {
            at: pair(first, 0),
            computed: 1,
            certified: 2
        })
    );
}

/// The exhaustive sweep at weight one: 22,027,674 pairs, maximum T 46 at
/// (1, 1), equal to the shipped certificate everywhere.
#[test]
fn the_weight_one_countdown_is_the_certificate() -> Result<(), Failure> {
    assert_eq!(
        sweep(1, 46, THRESHOLDS_W1)?,
        Sweep {
            pairs: 22_027_674,
            max: 46,
            argmax: pair(0x3bff, 0x3bff)
        }
    );
    assert_eq!(symmetry(1)?, 4 * ROW);
    Ok(())
}

/// The exhaustive sweep at half weight: maximum T 92, equal to the shipped
/// certificate everywhere.
#[test]
fn the_half_weight_countdown_is_the_certificate() -> Result<(), Failure> {
    let summary = sweep(2, 92, THRESHOLDS_W2)?;
    assert_eq!((summary.pairs, summary.max), (22_027_674, 92));
    assert_eq!(symmetry(2)?, 4 * ROW);
    Ok(())
}
