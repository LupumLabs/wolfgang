//! Alma's trusted host adapter and guest registration vocabulary.
//!
//! The guest registers a provider. Alma owns selection, file authorization,
//! decode admission, image assets, mode changes, and this embedded material.

/// Default-deny authority for the host-owned finder image preview provider.
pub const PREVIEW_CAPABILITY: &str = "finder.preview_image";

/// Bevy UI fragment adapter over the same filters as the offscreen renderer.
///
/// The host must bind an encoded-sRGB `Rgba8Unorm` texture, validated settings,
/// and its own glass opacity. This shader fits the image without cropping.
pub const UI_SHADER: &str = concat!(
    include_str!("../shaders/settings.wgsl"),
    include_str!("bindings.wgsl"),
    include_str!("../shaders/filters.wgsl"),
    include_str!("fragment.wgsl"),
);

/// Core module packaged against Alma's checked-in WIT by the host build tools.
pub const COMPONENT_WAT: &str = include_str!("component.wat");

/// Registration-only package. Initial update bypasses the re-wake filter;
/// this guest starts no tasks and therefore remains dormant after registration.
pub const MANIFEST_JSON: &str = include_str!("manifest.json");
