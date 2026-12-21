use super::super::{HabituationCurve, HabituationCurveError, HabituationParameter, UnitInterval};
use super::HabituationCurveBuilder;

impl HabituationCurveBuilder {
    /// Validates all scalar and relation invariants.
    ///
    /// # Errors
    ///
    /// Returns [`HabituationCurveError`] when a scalar is outside `[0, 1]`, the
    /// floor exceeds the base rate, or support outweighs the leader.
    pub fn build(self) -> Result<HabituationCurve, HabituationCurveError> {
        let base_rate = UnitInterval::new(HabituationParameter::BaseRate, self.base_rate)?;
        let floor_rate = UnitInterval::new(HabituationParameter::FloorRate, self.floor_rate)?;
        let firmness_gain =
            UnitInterval::new(HabituationParameter::FirmnessGain, self.firmness_gain)?;
        let unlike_firmness_weight = UnitInterval::new(
            HabituationParameter::UnlikeFirmnessWeight,
            self.unlike_firmness_weight,
        )?;
        let primary_weight =
            UnitInterval::new(HabituationParameter::PrimaryWeight, self.primary_weight)?;
        let support_weight =
            UnitInterval::new(HabituationParameter::SupportWeight, self.support_weight)?;
        let dead_zone = UnitInterval::new(HabituationParameter::DeadZone, self.dead_zone)?;

        if floor_rate.get() > base_rate.get() {
            return Err(HabituationCurveError::FloorRateExceedsBaseRate);
        }
        if support_weight.get() > primary_weight.get() {
            return Err(HabituationCurveError::SupportWeightExceedsPrimaryWeight);
        }

        Ok(HabituationCurve {
            base_rate,
            floor_rate,
            firmness_gain,
            unlike_firmness_weight,
            primary_weight,
            support_weight,
            dead_zone,
        })
    }
}
