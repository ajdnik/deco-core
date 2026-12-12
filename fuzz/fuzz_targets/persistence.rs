#![no_main]

use deco_core::*;
use deco_core_fuzz::{Input, assert_gas, assert_model, assert_oxygen, assert_tissues};
use libfuzzer_sys::fuzz_target;
use serde::{Serialize, de::DeserializeOwned};
use std::fmt::Debug;

fn round_trip<T: Serialize + DeserializeOwned + PartialEq + Debug>(value: &T) {
    let encoded = serde_json::to_vec(value).unwrap();
    let decoded: T = serde_json::from_slice(&encoded).unwrap();
    assert_eq!(&decoded, value);
}

fuzz_target!(|data: &[u8]| {
    // Raw JSON seeds and mutations exercise the actual serde entry points,
    // including the checked conversions used for private domain fields.
    if let Ok(gas) = serde_json::from_slice::<Gas>(data) {
        assert_gas(gas);
        round_trip(&gas);
    }
    if let Ok(gf) = serde_json::from_slice::<GradientFactors>(data) {
        assert_eq!(GradientFactors::new(gf.low(), gf.high()), Ok(gf));
        round_trip(&gf);
    }
    if let Ok(env) = serde_json::from_slice::<Environment>(data) {
        assert_eq!(
            Environment::new(env.surface_pressure(), env.meters_per_bar()),
            Ok(env)
        );
        round_trip(&env);
    }
    if let Ok(rebreather) = serde_json::from_slice::<Rebreather>(data) {
        assert_gas(rebreather.diluent());
        assert_eq!(
            Rebreather::new(rebreather.setpoint(), rebreather.diluent()),
            Ok(rebreather)
        );
        round_trip(&rebreather);
    }
    if let Ok(tissues) = serde_json::from_slice::<Tissues>(data) {
        assert_tissues(&tissues);
        round_trip(&tissues);
    }
    if let Ok(oxygen) = serde_json::from_slice::<OxygenExposure>(data) {
        assert_oxygen(&oxygen);
        round_trip(&oxygen);
    }
    if let Ok(snapshot) = serde_json::from_slice::<ModelSnapshot>(data) {
        if let Ok(model) = DecoModel::restore(snapshot) {
            assert_model(&model);
            round_trip(&snapshot);
        }
    }

    // Also start from well-formed state on every iteration, so arbitrary bytes
    // do not spend the entire run failing JSON syntax checks.
    let mut input = Input::new(data);
    let mut model = input.model();
    let depth = input.depth();
    let duration = input.duration();
    let gas = input.gas();
    model.record(depth, duration, gas).unwrap();
    let snapshot = model.snapshot();
    round_trip(&snapshot);
    let encoded = serde_json::to_vec(&snapshot).unwrap();
    let mut restored = DecoModel::restore(serde_json::from_slice(&encoded).unwrap()).unwrap();
    let next_depth = input.depth();
    let duration = input.duration();
    let gas = input.gas();
    assert_eq!(
        model.record_transit(depth, next_depth, duration, gas),
        restored.record_transit(depth, next_depth, duration, gas)
    );
    assert_eq!(model, restored);
    assert_model(&restored);

    let mut modified = snapshot;
    modified.version = u32::from(input.byte() % 3);
    modified.gradient_reference = Some(Bar::new(input.float()));
    let result = DecoModel::restore(modified);
    let reference = modified.gradient_reference.unwrap();
    if modified.version != 1
        || !reference.is_finite()
        || reference < modified.environment.surface_pressure()
    {
        assert!(result.is_err());
    } else {
        let restored = result.unwrap();
        assert_model(&restored);
        assert_eq!(restored.snapshot(), modified);
    }

    // Mutate a valid serialization as well as accepting completely arbitrary JSON.
    let mut corrupted = encoded;
    let index = usize::from(input.word()) % corrupted.len();
    corrupted[index] = input.byte();
    if let Ok(snapshot) = serde_json::from_slice::<ModelSnapshot>(&corrupted) {
        if let Ok(model) = DecoModel::restore(snapshot) {
            assert_model(&model);
        }
    }
});
