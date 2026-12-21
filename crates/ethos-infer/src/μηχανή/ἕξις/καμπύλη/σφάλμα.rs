/// Scalar named by a [`HabituationCurveError`](super::HabituationCurveError).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HabituationParameter {
    BaseRate,
    FloorRate,
    FirmnessGain,
    UnlikeFirmnessWeight,
    PrimaryWeight,
    SupportWeight,
    DeadZone,
}

impl core::fmt::Display for HabituationParameter {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::BaseRate => f.write_str("base_rate"),
            Self::FloorRate => f.write_str("floor_rate"),
            Self::FirmnessGain => f.write_str("firmness_gain"),
            Self::UnlikeFirmnessWeight => f.write_str("unlike_firmness_weight"),
            Self::PrimaryWeight => f.write_str("primary_weight"),
            Self::SupportWeight => f.write_str("support_weight"),
            Self::DeadZone => f.write_str("dead_zone"),
        }
    }
}

/// Invalid habituation-curve configuration.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum HabituationCurveError {
    /// A scalar is non-finite or outside `[0, 1]`.
    OutOfRange {
        parameter: HabituationParameter,
        value: f32,
    },
    /// Settled character must not learn faster than unformed character.
    FloorRateExceedsBaseRate,
    /// A co-engaged catalogue position must not outweigh the deed's leader.
    SupportWeightExceedsPrimaryWeight,
}

impl core::fmt::Display for HabituationCurveError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::OutOfRange { parameter, value } => {
                write!(
                    f,
                    "{parameter} must be finite and within [0, 1], got {value}"
                )
            }
            Self::FloorRateExceedsBaseRate => f.write_str("floor_rate must not exceed base_rate"),
            Self::SupportWeightExceedsPrimaryWeight => {
                f.write_str("support_weight must not exceed primary_weight")
            }
        }
    }
}

impl std::error::Error for HabituationCurveError {}
