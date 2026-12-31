# Kalos display

Bounded raster views, ISO BMFF (MP4) container inspection, clockless timed
media, in-house GIF and APNG animation compositing, and a closed library of
host-owned image shaders for the LUPUM ecosystem ([lupum.io](https://lupum.io/)).

Within LUPUM, `kalos-display` serves as the pure, zero-I/O visual presentation
kernel shared by **Alma** (preview panes and finder plugins on the host GPU),
**Marcellus** (bounded still, paged, and animated media inspection without
pulling in a runtime), and standalone deterministic or WebAssembly hosts. It
forbids `unsafe`, carries no build script, accepts only caller-authorized byte
slices, and adds zero runtime dependencies under its default and `gif` features.

| Feature | Adds |
| --- | --- |
| default | Dependency-free `Extent`, `Raster`, `View`, `Mode`, source admission (`Jpeg`, `Png`, `Gif`, `Pdf`, `Mp4`), `inspect_mp4` (ISO BMFF box tree, codec FourCCs, tracks, dimensions, duration, keyframes, fast-start), page navigation, the clockless `Timeline`, `Refusal`, embedded WGSL |
| `gif` | `Animation`: an in-house GIF codec and compositor, with no dependencies |
| `apng` | Animated PNG (`acTL`/`fcTL`/`fdAT`) backend behind `Animation`, using `png` already in the lock |
| `decode` | JPEG/PNG decoding fitted to a caller bound, with EXIF orientation; header-only `measure` |
| `gpu` | Native wgpu compute/readback adapter and `kalos-gallery` |

The document converter remains the `kalos` binary. Display has its own library
crate and executable; existing conversion behavior is unchanged.

## Render a gallery

From the Kalos checkout:

```sh
mkdir -p build
cargo run -p kalos-display --features gpu --bin kalos-gallery -- \
  ../alma/assets/HNCH2NUXUAAeWBR.jpg build/optical-study \
  --crop 365,3,349,350 --crop 365,364,349,351 --crop 119,106,107,118
```

Open `build/optical-study/index.html` in a browser. Each PNG is a real GPU
render. The browser selects those renders and compares them with the original;
it does not execute shaders. No server or network dependency is required.
Arrow keys select a mode when a form control is not focused; hold Space to
inspect the original. The comparison slider works by keyboard as well as mouse.

The output directory must be new. Input and crops are validated before creating
it. Each PNG is encoded in memory, then written to an exclusively created file
and synced; a failed run leaves its evidence in place. Contact-sheet tiles are
filtered with premultiplied alpha. The comparison clips the original and the
selected render to complementary sides, so each side shows one image.
The index is written and synced to a temporary file, then published last
through an exclusive hard link as the completion marker. This needs a filesystem
with hard-link support; it does not promise power-loss durability for the entire
directory. Use a new output directory to retry. Filenames and HTML contain only
fixed host vocabulary and numeric study indices, never input paths or decoded
metadata.

## Library boundary

```rust
use kalos_display::{Extent, Format, Medium, Mode, NaturalSize, Pages, Raster, Source};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let extent = Extent::new(32, 32)?;
    let source = Raster::new(extent, vec![255; extent.byte_len()])?;
    let detail = source.view().crop(8, 8, Extent::new(16, 16)?)?;
    assert_eq!(detail.extent().width(), 16);
    assert_eq!(Mode::Glass.name(), "glass");

    let admitted = Source::admit(b"%PDF-1.7")?;
    assert_eq!(admitted.format(), Format::Pdf);
    assert_eq!(admitted.format().medium(), Medium::Paged);
    let page = Pages::new(3)?.first();
    assert_eq!((page.number(), page.previous()), (1, None));
    let photo = NaturalSize::new(4032, 3024)?;
    assert_eq!(Extent::new(2048, 2048)?.fit(photo), Extent::new(2048, 1536)?);
    Ok(())
}
```

`Extent` admits only 1..=2048 pixels per axis. `Raster` owns exactly four bytes
per pixel, at most 16 MiB. `View` borrows that source, and nested crops are
relative to their parent view. `Debug` discloses dimensions and lengths, never
pixel data or document content. Callers supply already-authorized bytes; the
library accepts no paths, URLs, clocks, ECS entities, guest shader source, GPU
handles, or callbacks.

`Source::admit` refuses input over 8 MiB, then classifies it by its signature at
offset zero; `Format::medium` lets a host choose controls before decoding.
Signature-only classification reports `Format::Png` as `Medium::Still`; under
`apng`, a host probes `Animation::open` to detect APNG without copying plain
PNGs.
`Pages` holds a nonzero count and mints only in-range pages; navigation past
either end returns `None`, a no-op. `NaturalSize` admits at most 2^24 pixels, and
`Extent::fit` reduces it to a bound without upscaling. `Cancel` reads a
host-owned flag; the host sets it for supersession and for its own deadline.
`Refusal` is one closed taxonomy for every format, with fixed messages.

The optional decoder enables only JPEG and PNG and refuses PDF as `Unsupported`.
`measure` returns the oriented natural size without decoding pixels, though a
JPEG's preflight reads the whole input once for scan markers; `decode`
applies the same header step. `decode_exact` decodes a source no larger than a
bound without resampling: the bound, which holds for the oriented size, limits
the header axes before the budgets, so a larger source refuses as `Dimensions`
and nothing is reduced. A stored axis beyond the limit, the bound's longer axis
or 16384 for `measure` and `decode`, refuses as soon as the JPEG frame header or
PNG `IHDR` shows it, whatever damage follows; where only orientation decides,
the codec parses the remaining headers first, so a damaged stream there refuses
as `Invalid`. A JPEG is first scanned by our own header walk, before the codec
sees it: a stream without a frame refuses as `Invalid`, and more than 1024
marker segments before the first scan, or more than 100 scans, as `Exhausted`.
Before the first scan, the walk skips header payloads as the codec does; from it
on, every `FF DA` pair counts whose following bytes could be a scan header the
codec accepts (length `6 + 2 * Ns`, `Ns` 1 to 4, distinct ids, spectral and
approximation fields in range), so the count never falls below the scans the
codec parses, while random bytes after the image, such as a motion-photo
trailer, match about once per 2^42 bytes. The codec's header work grows with the
square of the segment count; it caps progressive scans at 100, a limit our count
reaches first, but not sequential ones, each of which restarts its MCU-row loop.
Both then refuse an axis beyond 16384, more than `NaturalSize::MAX_PIXELS`
pixels, or an overrun of the 64 MiB decode budget before pixel decoding
allocates. An empty axis in a header refuses as `Invalid`. The axis cap keeps
dimensions inside `i16`, clear of codec arithmetic that overflows near
`u16::MAX`. The budget covers the decoded buffer and, for a progressive JPEG or
one whose first scan omits components, an upper bound on the codec's whole-image
coefficient planes: two bytes per component per pixel, padded to the MCU grid. A
sequential JPEG whose first scan carries every component holds only row buffers
beyond its output; one whose first scan omits components holds whole-image
planes within the budget. Other codec internals, such as the JPEG input copy and
PNG inflate state, remain outside the budget, so this is not a process-memory
guarantee. A 16-bit PNG whose decoded buffer exceeds 64 MiB, or a progressive
RGB JPEG beyond about 7.4 megapixels, refuses as `Exhausted`. A sequential JPEG
whose first scan carries every component decodes up to
`NaturalSize::MAX_PIXELS`. A source within the bound decodes exactly as without
fitting. A larger one is reduced to `bound.fit(natural)`, read in place from the
decoder's buffer: 16-bit samples are first narrowed to 8-bit as the image crate
does, then a deterministic integer area average of premultiplied values rounds
once per channel, over encoded sRGB by default (`Light::Encoded`, matching
`decode`) or exact 16-bit linear light via `decode_with_light(...,
Light::Linear, ...)` (using a convex, strictly increasing IEC 61966-2-1 table
with exact nearest re-encoding). Fully transparent output RGB is zero.
Library-owned memory peaks, on a reduction, at the decoded buffer, the 16 MiB
fitted raster, and one 64 KiB row of sums; within the bound, at the typed decode
(at most 32 MiB) plus its RGBA8 conversion. A quarter turn then holds two RGBA8
rasters, the larger buffers already freed. `Invalid` covers what a codec
rejects; the image crate runs zune-jpeg non-strict, so a JPEG it recovers from,
such as a baseline stream cut short, decodes with its missing rows filled gray.
A panic inside a codec refuses as `Backend`. Only unwinding is contained: under
`panic = "abort"` a codec panic still aborts the process, and the panic hook
still runs with the codec's message. Cancellation is checked between stages,
before each source row a reduction reads, and immediately before the result is
built; the pixel decode itself is not preemptible, and a flag set after the last
check still returns success, so the host drops late results by its own
correlation. ICC color conversion is not implemented, and `decode` renders
stills only; animation is `Animation`'s, under `gif` or `apng`. Colors are treated as
sRGB-encoded RGBA8. This is not a color-managed archival viewer.

The shader has finite work per pixel and no time input. Sampling clamps to
the crop's texel centers, including for gradients and halos. Bilinear sampling
uses premultiplied alpha; fully transparent RGB is canonicalized to zero.
Effects operate in encoded sRGB for their artistic interpretation. Alpha is
retained from the sampled source, including after the kaleidoscope remap.

`Renderer` owns one device and one pipeline. Calls require an exclusive borrow
and retain no rendered image or input between calls. Each render has at most
one source texture, one output buffer, and one readback buffer, each capped at
16 MiB, plus a 32-byte uniform. Driver overhead is outside those payload caps.
Submission waits have a five-second timeout. A GPU error discards the pixels,
destroys the device, and retires the renderer so uncertain work is never retried
on that session. Construct a new renderer for a deliberate retry.

GPU initialization and compilation depend on the driver; the five-second bound
applies to submission polling, not initialization or a wedged driver call.
The synchronous readback adapter belongs on a host work lane, never Alma's
interaction frame. It does not spawn or schedule work on behalf of a caller.

## Timed media

A `Timeline` holds 1 to 65,536 frames with positive integer durations in a
`TimeBase` of 1 to 10^9 ticks per second, and a `Repeat`; a faster base would
put frames between the nanoseconds a `Duration` can name, so it refuses as
`Unsupported`. It reads no clock. The host passes the `Duration` elapsed since
playback began; `frame_at` returns the frame due, the last whose start has
passed within the current play, or the last frame once every play has ended,
held for good. `wake` returns when that answer next changes, so the host redraws
then and sleeps meanwhile; waking on time never skips a frame, and only a late
wake can. Frame times are exact ticks. The one rounding is per query, from exact
ticks to the host's `Duration`: `ticks` rounds down and `elapsed` up to the
nanosecond, so `ticks(d) >= k` exactly when `d >= elapsed(k)`,
`ticks(elapsed(k)) == k`, and nothing accumulates. `ticks` saturates at
`u64::MAX`, 584 years at the fastest base, after which the answer stands still.
An hour at 30000/1001 frames a second wakes on the nanosecond, where summing a
33 ms frame would wake 39.56 s early. A `Cue` is a frame minted by its timeline,
like a `Page`; `next` and `previous` return `None` at either end. The rule is a
pure function, so it holds in a Wasm guest as it does natively.

With `gif` or `apng`, `Animation` composites animated stills on demand: GIF87a
and GIF89a with an in-house codec under `gif`, and animated PNG
(`acTL`/`fcTL`/`fdAT`) under `apng`. `open` walks the structure without decoding
pixels, refuses a canvas plus its largest restoring rectangle beyond 64 MiB as
`Exhausted` before copying the input or allocating, and for `Format::Png`
without an `acTL` chunk before `IDAT` refuses as `Unsupported` without copying
so a host can fall back to `decode` for still PNGs. `render(cue, bound, cancel)`
composites any frame, fitted within the bound as `decode` fits, so a new bound
costs no recomposition; `render_into(cue, bound, &mut reuse, cancel)` does the
same while reusing a caller-owned `Vec<u8>` (such as the prior frame's
`Raster::into_rgba()`), never shrinking its capacity on error (clearing it if
output writing had begun) and reusing internal downscaling sums and APNG verify
scratch across frames so playback avoids per-frame pixel-buffer allocations;
`render_with_light(cue, bound, light, &mut reuse, cancel)` additionally selects
`Light::Encoded` or `Light::Linear` downscaling without recompositing; the result equals playing every frame from
the first, in any request order. A seek starts at the latest frame needing no history: the
first, one after a whole-canvas clear, one known from headers to overwrite the
canvas (whole-canvas non-restoring APNG frames using `BlendOp::Source` or an
opaque color type), or an untested candidate that drawing confirms covers the
canvas opaquely. A composite at or before the target is continued unless a frame
known to need no history or a saved canvas checkpoint is nearer, so playback
draws each frame once and backward scrubbing replays only from the nearest
checkpoint; with no held composite to continue, untested candidates above any
usable checkpoint are tried latest first, without clearing, each once. Up to 16
canvas checkpoints (the state beneath a frame, needing no restore buffer) fit
within the remaining 64 MiB composite budget after the canvas and largest
restore; they are captured once at least 8 non-restoring frames and 4
canvas-copies of decoded replay work have built up (when at least twice a
canvas copy of fuel remains so capture itself completes without exhausting),
thinned by smallest merged work gap when full, and loaded row by row under the
same 2^30 work budget and cancellation polling. Restoring frames before the
target are skipped without decoding, including fresh restoring frames, since
they undo themselves. Decoding costs the GIF LZW codes, strings, and pixels
reaching the canvas, or the APNG chunks, slices, rows, pixels, and verified
zlib bytes; saves, restores, clears, checkpoint copies, and searches draw on
2^30 units of work per render, a unit per row, pixel, verified byte, or frame
visited, and clearing visits only rows within the range ever painted, gaps
included, charging each, and zeroes only within each row's painted hull. A
render that spends its work refuses as `Exhausted`, keeping its progress, so
asking again continues. Cancellation is polled before each frame and trial,
after each row painted, saved, disposed, cleared, or copied for a checkpoint,
every 4096 GIF LZW codes, on APNG chunk boundaries and every 16 KiB of frame
data, and before the result is built; it keeps every completed step, and
partial APNG paint or checkpoint loads track completed rows so resuming
`BlendOp::Over`, Adam7, or a checkpoint restore never loses progress or
double-blends a row. `Animation` is `Send` and holds no thread or clock; a host
moves it to its worker per render. Beyond the 64 MiB composite budget (canvas,
largest restore, and checkpoints combined) it holds the source copy (8 MiB at
most), the frame index and timeline (about 4 MiB at 65,536 frames), row hulls
(8 bytes a row), 28 KiB of LZW tables (GIF) or one row buffer and `png` inflate
scratch under 1 MiB (APNG), the fitted raster (16 MiB at most), and one row of
sums. `decode`
refuses GIF as `Unsupported` and continues to decode PNG's default still `IDAT`.

For APNG, `open` validates `IHDR`, `PLTE`, `tRNS`, `acTL`, `fcTL`, `IDAT`,
`fdAT`, and `IEND` framing, CRCs on metadata chunks, monotonic sequence numbers,
subframe bounds, consecutive `IDAT` runs (while permitting ancillary chunks
between `fdAT` chunks of one frame), and exact frame count, normalizing
`DISPOSE_OP_PREVIOUS` on frame 0 to clear as the APNG specification requires.
Axes beyond 16384 refuse as `Dimensions`, matching `decode`. Individual frames
decode in a single `png::StreamingDecoder` pass with a reused 128 KiB inflate
window, in-place PNG scanline unfiltering, lazy per-frame span indexing with no
per-chunk vector, single-pass `IDAT`/`fdAT` CRC-32 verification in 16 KiB steps
with cancellation and budget polling, verified zlib Adler-32 completion, and
panic containment as `Backend`, row by row across all PNG color types,
1/2/4/8/16-bit depths, `tRNS` transparency, and Adam7 interlacing; 16-bit
samples narrow via `(sample + 128) / 257`, matching `decode`. A permanent frame decode error invalidates the held
composite so later seeks can skip a corrupt restoring overlay instead of
retrying it. `BlendOp::Source` overwrites straight RGBA8 verbatim;
`BlendOp::Over` uses exact integer straight-alpha Porter-Duff arithmetic with
unrounded weights `ws = 255 * sa`, `wd = da * (255 - sa)`, `w = ws + wd`, output
alpha `(w + 127) / 255`, and channel `(sc * ws + dc * wd + w / 2) / w` (single
rounding to nearest, half up). Delay denominators of 0 mean 100, and delays of
at most 10 ms (`100 * num <= den`) clamp to 100 ms; the timeline uses the LCM of
reduced frame denominators when it fits `TimeBase::MAX_PER_SECOND` and every
frame's tick count fits `u32`, otherwise the largest decimal base in `10^9..=10^4`
fitting every frame in `u32`, rounding cumulative presentation boundaries in
Q64.64 fixed point so long timelines never accumulate drift. `num_plays` of 0
repeats forever and `n` plays `n` times in total.

The codec is total on arbitrary bytes and follows browsers; where engines differ
it follows Chromium. Delays of 0 or 1 hundredths last 10. No loop extension
plays once, a count of 0 for ever, and `n` plays `n + 1` times; the last
well-formed `NETSCAPE2.0` or `ANIMEXTS1.0` count wins, read only from the
sub-block after the identifier. Disposal 2 clears to transparent, 3 and 4
restore, and the rest keep. The canvas starts transparent and grows to cover the
first frame; later frames are clipped. A transparent index applies only with its
flag; any other value is opaque, and one beyond the palette, or without one, is
black. The stream ends quietly at the trailer, an unknown block, a truncation, a
graphic control that is not one four-byte block, or a minimum code size beyond
8; frames before it remain, and only a stream with no frame refuses, as
`Invalid`. Within a frame, the end code, a code beyond the next free one, or the
end of data stops decoding and keeps what was drawn. Size 1 widens after its
first literal, as Chromium and giflib do; size 0 draws nothing. A first frame
that is interlaced and opaque copies its early rows down over rows later passes
fill, which shows only where its data ends early.

## Modes

Original, illuminated glass, crosshatched engraving, cyan blueprint, bronze
relief under a fixed raking light, plum halftone, radial prism, and a sixfold
kaleidoscope. There are no guest-provided numeric shader parameters or loop
bounds. A future mode is a reviewed code and catalogue change.

## Alma finder plugin

`kalos_display::alma` owns the WAT registration guest, manifest, and fragment
adapter. The host compiles the fixed WGSL on its existing Bevy device; the
compute/readback adapter is not used on the editor frame. Both adapters share
the same filter kernel and validated uniform encoding.

From the sibling Alma checkout, package the source component:

```sh
cargo run --example package_plugins
```

Use an explicit Alma config with this entry:

```json
{
  "plugins": {
    "plugins": [{
      "identity": "kalos",
      "enabled": true,
      "component_path": "build/plugins/kalos.wasm",
      "manifest_path": "build/plugins/kalos.manifest.json",
      "capabilities": {"finder.preview_image": true}
    }]
  }
}
```

Launch Alma with `ALMA_CONFIG` pointing to that config and the `plugin-runtime`
feature enabled. Open the file finder with Space, `s`, `f`, and select a JPEG
or PNG. Left/Right cycles modes; Escape closes the pane. Each reopening starts
at Original. The caption identifies the provider, mode, dimensions, and any
closed loading/refusal state.

The capability is default denied. It registers a fixed host provider and grants
no access to selected paths, bytes, input, GPU handles, or shader source. Alma
performs its normal workspace-policy read, owns the sole decode worker, and
invalidates images on selection changes, close, revocation, reload, failure, and
shutdown. See Alma's `docs/audit/2026-09-07-kalos-finder.adoc` for lifecycle and
resource limits. The local sibling path dependency is an integration checkout,
not an immutable release intake.

## Verification

```sh
cargo test -p kalos-display --no-default-features
cargo test -p kalos-display --features gif
cargo test -p kalos-display --features apng
cargo test -p kalos-display --features decode
cargo test -p kalos-display --all-features
cargo test -p kalos-display --features gpu -- --ignored
cargo check -p kalos-display --lib --target wasm32-unknown-unknown --features gif,apng,decode
cargo kani -p kalos-display --lib --features gif,apng
```

Every feature but `gpu` builds for `wasm32-unknown-unknown`; there a codec
panic aborts, since that target does not unwind. The optional `cargo kani`
command runs 33 `#[cfg(kani)]` symbolic proofs directly over the compiled Rust
core (`Extent`, `Mode`, bounded `View::crop`, `Pages`, `Format::sniff` prefixes
including 32-bit and 64-bit `largesize` MP4 `ftyp`, `mp4`
`parse_box_children`/`ftyp`/`stsd`/`stsz`/`stss` bounds, `TimeBase`, `Cue`,
`Timeline` least-change and `u64::MAX` hold, `Rect::clip`, `Dirty` hulls and
multi-row resumable clears, checkpoint budget/eviction, GIF
disposal/interlacing/bit-reader, APNG `over`/CRC-32
word-and-tail/Paeth/unfilter/Adam7/16-bit narrowing/raw-byte bounds, and
`resample` overlaps and unit-coverage linear sRGB). The `--ignored` GPU command
requires a real GPU and fails if none is available. It checks identity, alpha,
crop isolation, non-workgroup-aligned sizes, deterministic repeated output, all
eight modes, and device-loss retirement. Ordinary CI validates the WGSL and
uniform layout with Naga without requiring a GPU.

## Dependency intake

All runtime dependencies are optional. `image = 0.25.10` (MIT OR Apache-2.0)
supplies the bounded byte decoder and PNG encoder; only JPEG/PNG features are
enabled. `png = 0.18.1` (MIT OR Apache-2.0), already in the lock through `image`,
is an exact direct pin under `apng` with default features off; it decodes
individual APNG frames row by row and serves as the APNG test oracle. `zune-jpeg = 0.5.15` (MIT OR Apache-2.0 OR Zlib), already in the lock
through `image`, is an exact direct pin under `decode`: the JPEG budget mirrors
this version's marker loop, a differential test checks that mirror against the
codec's own header parse, and the pin makes every consumer, including one with
its own lockfile, resolve the audited version. It enables no features beyond
those `image` already enables. `wgpu = 29.0.4` (MIT OR Apache-2.0) supplies the
native Metal, Vulkan, and DX12 adapters with baseline features only, on the same
major as Alma's Bevy renderer. `futures-lite = 2.6.1` (MIT OR Apache-2.0) drives
native futures without introducing a task runtime. On Unix, `libc = 0.2.189`
(MIT OR Apache-2.0), already in wgpu's graph, lets `kalos-gallery` open input
nonblocking so a FIFO cannot stall it. Naga 29.0.4 and proptest 1.11 are
test-only direct dependencies; tempfile 3.27.0 supplies isolated
publication-test directories. `gif = 0.13.3` (MIT OR Apache-2.0), renamed
`gif-oracle` because the in-house codec's feature is `gif`, is a test-only
oracle with default features off; its encoder brings `weezl = 0.1.12` (MIT OR
Apache-2.0). The `gif` feature itself adds no dependency. The workspace lock
fixes the transitive intake.

No crate in this workspace has a build script. GPU backend dependencies do
carry their platform build tooling. The default model and `gif` feature have no
runtime dependencies or I/O. `kalos-display` targets Rust 1.88 or newer (while
the `kalos` document converter targets Rust 1.92).
