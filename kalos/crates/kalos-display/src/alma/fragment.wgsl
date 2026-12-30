@fragment
fn fragment(in: UiVertexOutput) -> @location(0) vec4<f32> {
    let available = max(in.size, vec2(1.0));
    let image_size = vec2<f32>(settings.output.xy);
    let fit = min(available.x / image_size.x, available.y / image_size.y);
    let origin = (available - image_size * fit) * 0.5;
    let point = (in.uv * available - origin) / fit;
    if any(point < vec2(0.0)) || any(point >= image_size) {
        return vec4(0.0);
    }
    let color = shade(point);
    return vec4(srgb_to_linear_rgb(color.rgb), color.a * opacity);
}
