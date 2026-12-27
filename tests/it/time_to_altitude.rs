//! How long to stay at the surface before the model permits an altitude.

use crate::common::*;
use deco_core::{DecoModel, Error, Field, Gas, Meters, Minutes};

const MILLISECOND: Minutes = Minutes::from_millis(1);

/// Straight out of a dive on `gas`, without owing a stop.
fn surfaced(gas: Gas, depth: f64, minutes: f64) -> DecoModel {
    let mut model = surface_model();
    model.record(m(depth), mins(minutes), gas).unwrap();
    model
        .record_transit(m(depth), Meters::ZERO, mins(depth / 9.0), gas)
        .unwrap();
    model
}

fn after(model: &DecoModel, wait: Minutes) -> DecoModel {
    let mut rested = *model;
    rested.surface_interval(wait).unwrap();
    rested
}

#[test]
fn the_wait_is_exact_to_the_millisecond() {
    let trimix = Gas::from_percent(18, 45).unwrap();
    let dives = [
        surfaced(Gas::AIR, 30.0, 12.0),
        surfaced(Gas::AIR, 18.0, 45.0),
        surfaced(trimix, 45.0, 8.0),
        loaded(),
    ];
    for model in dives {
        for altitude in [1000.0, 2400.0, 3500.0] {
            let altitude = m(altitude);
            let wait = model.time_to_altitude(altitude).unwrap().unwrap();
            assert!(after(&model, wait).permits_altitude(altitude));
            if wait > Minutes::ZERO {
                assert!(!after(&model, wait - MILLISECOND).permits_altitude(altitude));
            }
        }
    }
}

#[test]
fn a_higher_altitude_never_takes_less_time() {
    let model = surfaced(Gas::AIR, 30.0, 12.0);
    let mut last = Minutes::ZERO;
    for altitude in (0..=3500).step_by(250) {
        let wait = model.time_to_altitude(Meters::new(altitude));
        let wait = wait.unwrap().unwrap();
        assert!(wait >= last, "{altitude} m");
        last = wait;
    }
    assert!(last > mins(5.0));
}

#[test]
fn an_altitude_already_permitted_takes_no_time() {
    let model = surface_model();
    assert!(model.permits_altitude(m(2400.0)));
    assert_eq!(model.time_to_altitude(m(2400.0)), Ok(Some(Minutes::ZERO)));
    assert_eq!(
        loaded().time_to_altitude(m(-10.0)).map(|w| w.is_some()),
        Ok(true)
    );
}

#[test]
fn an_altitude_no_one_at_this_surface_may_go_to_has_no_wait() {
    // Under a third of an atmosphere, which even a rested diver cannot take.
    assert_eq!(surface_model().time_to_altitude(m(9500.0)), Ok(None));
    // No pressure at all.
    assert_eq!(surface_model().time_to_altitude(m(60_000.0)), Ok(None));
}

#[test]
fn a_horizon_too_short_has_no_wait() {
    let model = surfaced(Gas::AIR, 30.0, 12.0);
    let altitude = m(2400.0);
    let wait = model.time_to_altitude(altitude).unwrap().unwrap();
    assert_eq!(
        model.time_to_altitude_within(altitude, wait - MILLISECOND),
        Ok(None)
    );
    assert_eq!(
        model.time_to_altitude_within(altitude, wait),
        Ok(Some(wait))
    );
}

#[test]
fn a_horizon_has_to_be_positive() {
    for horizon in [Minutes::ZERO, Minutes::from_millis(-1)] {
        assert_eq!(
            surface_model().time_to_altitude_within(m(2400.0), horizon),
            Err(Error::InvalidInput(Field::Duration))
        );
    }
    let longest = Minutes::from_millis(i64::MAX);
    assert_eq!(
        surface_model().time_to_altitude_within(m(2400.0), longest),
        Ok(Some(Minutes::ZERO))
    );
}

#[test]
fn a_ceiling_that_comes_back_is_not_missed() {
    // A diver settled on heliox near the surface. On air the helium leaves
    // first and the ceiling rises, then nitrogen takes its place and the
    // ceiling comes back down.
    let heliox = Gas::from_percent(21, 79).unwrap();
    let mut model = surface_model();
    model.record(m(1.0), mins(20_000.0), heliox).unwrap();

    let altitude = m(7800.0);
    assert!(!model.permits_altitude(altitude));
    assert!(after(&model, mins(120.0)).permits_altitude(altitude));
    assert!(!after(&model, mins(900.0)).permits_altitude(altitude));

    let window = model.time_to_altitude_within(altitude, mins(240.0));
    assert!(window.unwrap().unwrap() < mins(10.0));
    assert_eq!(model.time_to_altitude(altitude), Ok(None));

    // Permitted at the moment, and not for good.
    let altitude = m(7000.0);
    assert!(model.permits_altitude(altitude));
    assert_eq!(model.time_to_altitude(altitude), Ok(None));
}
