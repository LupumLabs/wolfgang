use burn::record::{FullPrecisionSettings, NamedMpkFileRecorder};

/// Ὁ recorder τοῦ σημείου: the checkpoint serialization format.
///
/// Named `MessagePack` at full (f32) precision: self-describing and
/// backend-agnostic, so a module trained under `Autodiff<NdArray>` and projected
/// with `.valid()` loads losslessly over plain `NdArray`. Writer and reader must
/// use the same recorder, so it is named once, here.
pub type CheckpointRecorder = NamedMpkFileRecorder<FullPrecisionSettings>;
