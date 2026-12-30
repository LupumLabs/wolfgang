use kalos_display::{Extent, Mode, Raster, RasterError, SHADER};
use proptest::prelude::*;

proptest! {
    #[test]
    fn only_bounded_nonempty_extents_exist(width in any::<u32>(), height in any::<u32>()) {
        let extent = Extent::new(width, height);
        prop_assert_eq!(extent.is_ok(), (1..=Extent::MAX_AXIS).contains(&width)
            && (1..=Extent::MAX_AXIS).contains(&height));
        if let Ok(extent) = extent {
            prop_assert_eq!(extent.byte_len() as u64, u64::from(width) * u64::from(height) * 4);
        }
    }

    #[test]
    fn crop_admission_matches_wide_arithmetic(x in any::<u32>(), y in any::<u32>(), w in 1..128u32, h in 1..128u32) {
        let source = Raster::new(Extent::new(64, 48).unwrap(), vec![0; 64 * 48 * 4]).unwrap();
        let result = source.view().crop(x, y, Extent::new(w, h).unwrap());
        prop_assert_eq!(result.is_ok(), u64::from(x) + u64::from(w) <= 64
            && u64::from(y) + u64::from(h) <= 48);
    }

    #[test]
    fn rgba_length_is_exact(width in 1..64u32, height in 1..64u32, delta in -1i32..2) {
        let extent = Extent::new(width, height).unwrap();
        let len = usize::try_from(i64::try_from(extent.byte_len()).unwrap() + i64::from(delta)).unwrap();
        prop_assert_eq!(Raster::new(extent, vec![0; len]).is_ok(), delta == 0);
    }
}

#[test]
fn nested_crops_cannot_escape_parent() {
    let source = Raster::new(Extent::new(8, 8).unwrap(), vec![0; 256]).unwrap();
    let extent = Extent::new(2, 2).unwrap();
    let crop = source.view().crop(2, 2, extent).unwrap();
    assert!(crop.crop(0, 0, extent).is_ok());
    assert_eq!(
        crop.crop(1, 0, extent).unwrap_err(),
        RasterError::CropOutsideSource
    );
    assert_eq!(
        crop.crop(u32::MAX, 0, extent).unwrap_err(),
        RasterError::CropOutsideSource
    );
}

#[test]
fn pixel_payload_is_redacted() {
    let source = Raster::new(Extent::new(1, 1).unwrap(), vec![83, 69, 67, 82]).unwrap();
    assert!(!format!("{source:?} {:?}", source.view()).contains("83"));
}

#[test]
fn mode_cycles_and_shared_uniforms_preserve_crop_coordinates() {
    let extent = Extent::new(8, 6).unwrap();
    let source = Raster::new(extent, vec![0; extent.byte_len()]).unwrap();
    let crop = source
        .view()
        .crop(2, 1, Extent::new(4, 3).unwrap())
        .unwrap();
    let mut mode = Mode::Original;
    for expected in Mode::ALL {
        assert_eq!(mode, expected);
        assert_eq!(mode.next().previous(), mode);
        let uniform = crop.shader_uniform(extent, mode);
        assert_eq!(uniform[0], extent.shader_output(mode));
        assert_eq!(uniform[1], [2, 1, 4, 3]);
        mode = mode.next();
    }
    assert_eq!(mode, Mode::Original);
    assert_eq!(source.into_rgba(), vec![0; extent.byte_len()]);
}

#[test]
fn shader_is_valid_and_uniform_layout_matches_host() {
    let module = naga::front::wgsl::parse_str(SHADER).expect("embedded shader must parse");
    let _ = naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::empty(),
    )
    .validate(&module)
    .expect("embedded shader must validate without optional capabilities");
    let settings = module
        .types
        .iter()
        .find(|(_, ty)| ty.name.as_deref() == Some("Settings"))
        .unwrap()
        .1;
    let naga::TypeInner::Struct { members, span } = &settings.inner else {
        panic!("settings must be a struct");
    };
    assert_eq!(*span, 32);
    assert_eq!(
        members
            .iter()
            .map(|member| member.offset)
            .collect::<Vec<_>>(),
        [0, 16]
    );
}
