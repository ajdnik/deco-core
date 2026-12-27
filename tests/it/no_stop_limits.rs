//! No-stop limits on a loop and from a pressure, beside the open-circuit ones.

use crate::common::*;
use deco_core::{Bar, DecoModel, Error, Field, Gas, Meters, Minutes, Ndl, Rebreather};

fn air_loop() -> Rebreather {
    Rebreather::new(bar(1.3), Gas::AIR).unwrap()
}

/// A diver part way through a dive, who owes nothing.
fn mid_dive() -> DecoModel {
    let mut model = surface_model();
    model.record(m(18.0), mins(20.0), Gas::AIR).unwrap();
    assert!(!model.in_decompression());
    model
}

#[test]
fn a_pressure_and_its_depth_have_the_same_limit() {
    let ccr = air_loop();
    for model in [surface_model(), mid_dive(), loaded()] {
        for depth in [0.0, 3.0, 9.5, 14.0, 21.0, 30.0, 55.0] {
            let depth = m(depth);
            let ambient = model.environment().ambient_at(depth);
            assert_eq!(
                model.no_decompression_limit(depth, Gas::AIR),
                model.no_decompression_limit_pressure(ambient, Gas::AIR)
            );
            assert_eq!(
                model.loop_no_decompression_limit(depth, &ccr),
                model.loop_no_decompression_limit_pressure(ambient, &ccr)
            );
            let short = mins(20.0);
            assert_eq!(
                model.no_decompression_limit_within(depth, Gas::AIR, short),
                model.no_decompression_limit_pressure_within(ambient, Gas::AIR, short)
            );
            assert_eq!(
                model.loop_no_decompression_limit_within(depth, &ccr, short),
                model.loop_no_decompression_limit_pressure_within(ambient, &ccr, short)
            );
        }
    }
}

#[test]
fn a_loop_limit_is_where_the_obligation_starts() {
    let ccr = air_loop();
    for model in [surface_model(), mid_dive()] {
        for depth in [24.0, 30.0, 45.0, 60.0] {
            let depth = m(depth);
            let Ndl::Limit(limit) = model.loop_no_decompression_limit(depth, &ccr).unwrap() else {
                panic!("{depth} on the loop has a limit");
            };
            let owes_after = |time| {
                let mut probe = model;
                probe.record_loop(depth, time, &ccr).unwrap();
                probe.in_decompression()
            };
            assert!(!owes_after(limit));
            assert!(owes_after(limit + Minutes::from_millis(1)));
        }
    }
}

#[test]
fn a_loop_past_its_diluent_has_the_open_circuit_limit() {
    // Past 52 m an air diluent alone delivers 1.3 bar: the loop is air.
    let model = surface_model();
    for depth in [55.0, 70.0] {
        assert_eq!(
            model.loop_no_decompression_limit(m(depth), &air_loop()),
            model.no_decompression_limit(m(depth), Gas::AIR)
        );
    }
}

#[test]
fn a_loop_of_nearly_pure_oxygen_has_no_limit() {
    // At 6 m the loop holds 1.3 of 1.6 bar as oxygen, and at 3 m nothing else.
    let model = surface_model();
    for depth in [3.0, 6.0, 15.0] {
        assert_eq!(
            model.loop_no_decompression_limit(m(depth), &air_loop()),
            Ok(Ndl::Unlimited)
        );
    }
    // The equilibrium the search ends on is the loop's and not the diluent's.
    assert!(matches!(
        model.no_decompression_limit(m(15.0), Gas::AIR),
        Ok(Ndl::Limit(_))
    ));
}

#[test]
fn a_richer_setpoint_never_shortens_the_limit() {
    let model = mid_dive();
    let mut previous = Minutes::ZERO;
    // All above the 1.05 bar an air diluent delivers at 40 m by itself.
    for setpoint in [1.1, 1.2, 1.3, 1.4] {
        let ccr = Rebreather::new(bar(setpoint), Gas::AIR).unwrap();
        let Ok(Ndl::Limit(limit)) = model.loop_no_decompression_limit(m(40.0), &ccr) else {
            panic!("40 m has a limit at {setpoint} bar");
        };
        assert!(limit > previous, "{setpoint} bar gives {limit}");
        previous = limit;
    }
}

#[test]
fn every_limit_reports_an_existing_obligation() {
    let model = loaded();
    let (depth, ambient, ccr) = (m(30.0), bar(4.0), air_loop());
    assert!(model.in_decompression());
    for limit in [
        model.no_decompression_limit(depth, Gas::AIR),
        model.no_decompression_limit_pressure(ambient, Gas::AIR),
        model.loop_no_decompression_limit(depth, &ccr),
        model.loop_no_decompression_limit_pressure(ambient, &ccr),
    ] {
        assert_eq!(limit, Ok(Ndl::AlreadyInDecompression));
    }
}

#[test]
fn bad_input_is_named_for_what_was_given() {
    let (model, ccr) = (surface_model(), air_loop());
    let named = |field| Err(Error::InvalidInput(field));
    for depth in [Meters::from_bits(-1), m(200.0)] {
        assert_eq!(
            model.no_decompression_limit(depth, Gas::AIR),
            named(Field::Depth)
        );
        assert_eq!(
            model.loop_no_decompression_limit(depth, &ccr),
            named(Field::Depth)
        );
    }
    for ambient in [Bar::ZERO, Bar::MAX + Bar::from_bits(1)] {
        assert_eq!(
            model.no_decompression_limit_pressure(ambient, Gas::AIR),
            named(Field::AmbientPressure)
        );
        assert_eq!(
            model.loop_no_decompression_limit_pressure(ambient, &ccr),
            named(Field::AmbientPressure)
        );
    }
    assert_eq!(
        model.loop_no_decompression_limit_within(m(30.0), &ccr, Minutes::ZERO),
        named(Field::Duration)
    );
    assert_eq!(
        model.no_decompression_limit_pressure_within(bar(4.0), Gas::AIR, Minutes::ZERO),
        named(Field::Duration)
    );
}

#[test]
fn the_longest_horizon_a_duration_can_hold_is_searched() {
    let (model, forever) = (surface_model(), Minutes::from_millis(i64::MAX));
    assert_eq!(
        model.no_decompression_limit_within(m(3.0), Gas::AIR, forever),
        Ok(Ndl::Unlimited)
    );
    let Ok(Ndl::Limit(limit)) = model.no_decompression_limit_within(m(30.0), Gas::AIR, forever)
    else {
        panic!("30 m has a limit");
    };
    let millisecond = Minutes::from_millis(1);
    let mut probe = model;
    probe.record(m(30.0), limit, Gas::AIR).unwrap();
    assert!(!probe.in_decompression());
    probe = model;
    probe
        .record(m(30.0), limit + millisecond, Gas::AIR)
        .unwrap();
    assert!(probe.in_decompression());
    // And so is the shortest.
    assert_eq!(
        model.no_decompression_limit_within(m(30.0), Gas::AIR, millisecond),
        Ok(Ndl::BeyondHorizon(millisecond))
    );
}
