#![cfg(feature = "gpu")]

use kalos_display::{Extent, Mode, Raster, Renderer};

#[test]
#[ignore = "requires a real GPU; run explicitly for raster acceptance"]
fn catalogue_preserves_identity_crop_alpha_and_repeatability() {
    let mut renderer = futures_lite::future::block_on(Renderer::new()).unwrap();
    let extent = Extent::new(19, 13).unwrap();
    let mut pixels = Vec::new();
    for y in 0..13u8 {
        for x in 0..19u8 {
            pixels.extend([x * 11, y * 19, 120, 255]);
        }
    }
    let source = Raster::new(extent, pixels).unwrap();
    let original = renderer
        .render(source.view(), extent, Mode::Original)
        .unwrap();
    for (actual, expected) in original.rgba().iter().zip(source.rgba()) {
        assert!(actual.abs_diff(*expected) <= 1);
    }
    for mode in Mode::ALL {
        let first = renderer.render(source.view(), extent, mode).unwrap();
        let repeated = renderer.render(source.view(), extent, mode).unwrap();
        assert_eq!(
            first.rgba(),
            repeated.rgba(),
            "{} must be deterministic",
            mode.name()
        );
        assert!(
            first
                .rgba()
                .as_chunks::<4>()
                .0
                .iter()
                .all(|pixel| pixel[3] == 255)
        );
        if mode != Mode::Original {
            assert_ne!(
                first.rgba(),
                original.rgba(),
                "{} must affect the image",
                mode.name()
            );
        }
    }
    let bands = Raster::new(
        Extent::new(2, 1).unwrap(),
        vec![255, 0, 0, 255, 0, 0, 255, 255],
    )
    .unwrap();
    let red = bands.view().crop(0, 0, Extent::new(1, 1).unwrap()).unwrap();
    let enlarged = renderer
        .render(red, Extent::new(31, 17).unwrap(), Mode::Original)
        .unwrap();
    assert!(
        enlarged
            .rgba()
            .as_chunks::<4>()
            .0
            .iter()
            .all(|pixel| *pixel == [255, 0, 0, 255])
    );
    let alpha = Raster::new(Extent::new(2, 1).unwrap(), vec![255, 0, 0, 0, 0, 0, 0, 255]).unwrap();
    let midpoint = renderer
        .render(alpha.view(), Extent::new(1, 1).unwrap(), Mode::Original)
        .unwrap();
    assert_eq!(&midpoint.rgba()[..3], [0, 0, 0]);
    assert!(midpoint.rgba()[3].abs_diff(128) <= 1);
}
