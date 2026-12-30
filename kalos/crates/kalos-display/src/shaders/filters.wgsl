// Clamp within the crop, not the texture: adjacent panels must never bleed in.
fn texel(p: vec2<i32>) -> vec4<f32> {
    let lo = vec2<i32>(settings.crop.xy);
    let hi = lo + vec2<i32>(settings.crop.zw) - vec2<i32>(1);
    let c = textureLoad(source, clamp(p, lo, hi), 0);
    return vec4(c.rgb * c.a, c.a);
}

fn sample(uv: vec2<f32>) -> vec4<f32> {
    let p = vec2<f32>(settings.crop.xy) + uv * vec2<f32>(settings.crop.zw) - 0.5;
    let base = vec2<i32>(floor(p));
    let f = fract(p);
    let c = mix(mix(texel(base), texel(base + vec2(1, 0)), f.x),
        mix(texel(base + vec2(0, 1)), texel(base + vec2(1, 1)), f.x), f.y);
    return vec4(c.rgb / max(c.a, 0.000001), c.a);
}

fn luma(c: vec3<f32>) -> f32 { return dot(c, vec3(0.2126, 0.7152, 0.0722)); }

fn gradient(uv: vec2<f32>) -> vec2<f32> {
    let d = 1.0 / vec2<f32>(settings.crop.zw);
    return vec2(luma(sample(uv + vec2(d.x, 0.0)).rgb) - luma(sample(uv - vec2(d.x, 0.0)).rgb),
        luma(sample(uv + vec2(0.0, d.y)).rgb) - luma(sample(uv - vec2(0.0, d.y)).rgb));
}

fn shade(point: vec2<f32>) -> vec4<f32> {
    let size = vec2<f32>(settings.output.xy);
    let id = vec2<u32>(point);
    var uv = point / size;
    let mode = settings.output.z;
    if mode == 7u {
        let p = (uv - 0.5) * vec2(size.x / size.y, 1.0);
        let radius = length(p);
        // A finite sixfold fold, with a defined center and no clock.
        let angle = atan2(p.y, p.x + 0.000001);
        let sector = 1.04719755;
        let folded = abs((angle + sector * 0.5) - floor((angle + sector * 0.5) / sector) * sector - sector * 0.5);
        uv = vec2(0.5) + radius * vec2(cos(folded), sin(folded));
    }
    let original = sample(uv);
    var color = original.rgb;
    let gray = luma(color);
    switch mode {
        case 1u: {
            let d = 2.4 / vec2<f32>(settings.crop.zw);
            var halo = vec3(0.0);
            for (var y = -2; y <= 2; y++) {
                for (var x = -2; x <= 2; x++) {
                    let c = sample(uv + vec2<f32>(f32(x), f32(y)) * d).rgb;
                    halo += max(c - 0.25, vec3(0.0));
                }
            }
            let rich = max(mix(vec3(gray), color, 1.35), vec3(0.0));
            color = 1.0 - exp(-(rich * 1.35 + halo * 0.055));
        }
        case 2u: {
            let paper = vec3(0.94, 0.89, 0.76);
            let hatch_a = smoothstep(0.38, 0.52, abs(sin((point.x + point.y) * 0.68)));
            let hatch_b = smoothstep(0.38, 0.52, abs(sin((point.x - point.y) * 0.73)));
            var ink = mix(0.10, 1.0, hatch_a);
            ink = mix(ink, ink * hatch_b, 1.0 - smoothstep(0.12, 0.48, gray));
            ink = mix(ink, 1.0, smoothstep(0.20, 0.85, gray));
            ink *= 1.0 - clamp(length(gradient(uv)) * 2.8, 0.0, 0.85);
            color = mix(vec3(0.10, 0.12, 0.11), paper, ink);
        }
        case 3u: {
            let edge = smoothstep(0.025, 0.34, length(gradient(uv)));
            let grid = select(0.0, 0.035, id.x % 32u == 0u || id.y % 32u == 0u);
            color = mix(vec3(0.025, 0.09, 0.19) + grid + gray * 0.10,
                vec3(0.56, 0.90, 0.98), edge);
        }
        case 4u: {
            let g = gradient(uv);
            let normal = normalize(vec3(-g * 7.0, 1.0));
            let light = normalize(vec3(-0.55, -0.65, 0.65));
            let diffuse = max(dot(normal, light), 0.0);
            let specular = pow(max(dot(reflect(-light, normal), vec3(0.0, 0.0, 1.0)), 0.0), 24.0);
            let bronze = mix(vec3(0.10, 0.17, 0.15), vec3(0.72, 0.43, 0.17), smoothstep(0.02, 0.45, gray));
            color = bronze * (0.22 + diffuse * 1.10) + vec3(1.0, 0.81, 0.48) * specular * 0.7;
        }
        case 5u: {
            let cell = 6.0;
            let center = (floor(point / cell) + 0.5) * cell;
            let tone = luma(sample(center / size).rgb);
            let distance = length(fract(point / cell) - 0.5);
            let radius = sqrt(1.0 - tone) * 0.65;
            let dot_ink = 1.0 - smoothstep(radius - 0.07, radius + 0.07, distance);
            color = mix(vec3(0.97, 0.88, 0.72), vec3(0.22, 0.12, 0.20), dot_ink);
        }
        case 6u: {
            let radial = uv - 0.5;
            let offset = radial * (0.018 + dot(radial, radial) * 0.045);
            color = vec3(sample(uv + offset).r, original.g, sample(uv - offset).b);
            color = max(color * 1.12, vec3(0.0));
        }
        default: {}
    }
    return vec4(clamp(color, vec3(0.0), vec3(1.0)), original.a);
}
