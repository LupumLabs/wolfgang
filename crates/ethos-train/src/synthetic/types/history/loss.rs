#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Loss(f32);

impl Loss {
    pub(crate) fn new(value: f32) -> Option<Self> {
        value.is_finite().then_some(Self(value))
    }

    pub(super) const fn get(self) -> f32 {
        self.0
    }
}
