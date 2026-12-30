@compute @workgroup_size(8, 8)
fn main(@builtin(global_invocation_id) id: vec3<u32>) {
    if any(id.xy >= settings.output.xy) { return; }
    pixels[id.y * settings.output.x + id.x] = pack4x8unorm(shade(vec2<f32>(id.xy) + 0.5));
}
