#import bevy_ui::ui_vertex_output::UiVertexOutput
#import bevy_render::color_operations::srgb_to_linear_rgb

@group(1) @binding(0) var<uniform> settings: Settings;
@group(1) @binding(1) var source: texture_2d<f32>;
@group(1) @binding(2) var<uniform> opacity: f32;
