/// `HabituationCurve`: the validated knobs of the deterministic ἐθισμός recurrence.
///
/// English by the naming convention: a settling rate is a dynamics
/// hyperparameter, not an Aristotelian quantity. Β.1-4 supplies the
/// qualitative constraints: like activities form dispositions (1103b21-25),
/// excess and deficiency destroy while the mean preserves (1104a11-27), and a
/// virtuous agent acts from a firm state (1105a28-b9). The recurrence, its
/// nonzero floor, its weights, its test of a like deed, its projection dead
/// zone, and all numeric defaults are model choices.
///
/// Every scalar lies in `[0, 1]`, `floor_rate <= base_rate`, and
/// `support_weight <= primary_weight`. Together with the clamped update site,
/// these invariants keep the recurrence finite and bounded.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct HabituationCurve {
    base_rate: UnitInterval,
    floor_rate: UnitInterval,
    firmness_gain: UnitInterval,
    unlike_firmness_weight: UnitInterval,
    primary_weight: UnitInterval,
    support_weight: UnitInterval,
    dead_zone: UnitInterval,
}

#[path = "accessors.rs"]
mod accessors;
#[path = "defaults.rs"]
mod defaults;
#[path = "unit_interval.rs"]
mod unit_interval;
#[path = "οἰκοδόμος/mod.rs"]
mod οἰκοδόμος;
#[path = "σφάλμα.rs"]
mod σφάλμα;

use self::unit_interval::UnitInterval;
pub use self::οἰκοδόμος::HabituationCurveBuilder;
pub use self::σφάλμα::{HabituationCurveError, HabituationParameter};

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
