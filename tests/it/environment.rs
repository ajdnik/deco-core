//! Moving between sites, and time out of the water on something other than
//! air at the site's surface pressure.

use crate::common::*;
use deco_core::*;

fn lake() -> Environment {
    Environment::fresh_at_altitude(m(2000.0)).unwrap()
}

fn limit(model: &DecoModel, depth: f64) -> Minutes {
    match model.no_decompression_limit(m(depth), Gas::AIR) {
        Ok(Ndl::Limit(time)) => time,
        other => panic!("expected a no-stop limit at {depth} m, got {other:?}"),
    }
}

#[test]
fn a_surface_interval_on_air_is_the_plain_surface_interval() {
    let mut plain = loaded();
    let mut on_air = plain;
    let mut at_pressure = plain;
    let hour = mins(60.0);
    plain.surface_interval(hour).unwrap();
    on_air.surface_interval_on(hour, Gas::AIR).unwrap();
    at_pressure
        .surface_interval_at(Bar::STANDARD_ATMOSPHERE, hour, Gas::AIR)
        .unwrap();
    assert_eq!(plain, on_air);
    assert_eq!(plain, at_pressure);
    assert_eq!(plain.snapshot().gradient_reference, None);
}

#[test]
fn surface_oxygen_clears_nitrogen_faster_and_charges_the_oxygen_clocks() {
    let mut on_air = loaded();
    let mut on_oxygen = on_air;
    let before = on_air;
    let half_hour = mins(30.0);
    on_air.surface_interval(half_hour).unwrap();
    on_oxygen
        .surface_interval_on(half_hour, Gas::OXYGEN)
        .unwrap();

    for i in 0..COMPARTMENTS {
        assert!(
            on_oxygen.tissues().nitrogen()[i].to_f64() < on_air.tissues().nitrogen()[i].to_f64()
        );
    }
    // On air the CNS clock decays. On oxygen at 1 bar it runs.
    assert!(on_air.oxygen().cns_percent().to_f64() < before.oxygen().cns_percent().to_f64());
    assert!(on_oxygen.oxygen().cns_percent().to_f64() > before.oxygen().cns_percent().to_f64());
    assert!(on_oxygen.oxygen().otu().to_f64() > before.oxygen().otu().to_f64());
    assert_eq!(
        on_air.oxygen().otu().to_f64(),
        before.oxygen().otu().to_f64()
    );
    assert_eq!(on_oxygen.snapshot().gradient_reference, None);

    // EAN50 at the surface is 0.51 bar, just over the threshold: charged.
    // EAN40 is under it: the clock decays as on air.
    let mut on_ean40 = before;
    on_ean40
        .surface_interval_on(half_hour, nitrox(0.40).unwrap())
        .unwrap();
    close(
        on_ean40.oxygen().cns_percent().to_f64(),
        on_air.oxygen().cns_percent().to_f64(),
        1e-12,
    );
}

#[test]
fn a_flight_off_gasses_towards_cabin_pressure() {
    let cabin = atmospheric_pressure(m(2400.0));
    let mut flown = loaded();
    let mut grounded = flown;
    let before = flown;
    let two_hours = mins(120.0);
    flown
        .surface_interval_at(cabin, two_hours, Gas::AIR)
        .unwrap();
    grounded.surface_interval(two_hours).unwrap();
    for i in 0..COMPARTMENTS {
        assert!(flown.tissues().nitrogen()[i].to_f64() < grounded.tissues().nitrogen()[i].to_f64());
    }
    // The CNS clock decays the same either way.
    assert_eq!(flown.oxygen(), grounded.oxygen());
    assert!(flown.oxygen().cns_percent().to_f64() < before.oxygen().cns_percent().to_f64());
}

#[test]
fn intervals_validate_and_are_atomic() {
    let mut model = loaded();
    let before = model;
    let hour = mins(60.0);
    for bad in [0.0, -1.0] {
        assert_eq!(
            model.surface_interval_at(bar(bad), hour, Gas::AIR),
            Err(Error::InvalidInput(Field::AmbientPressure))
        );
    }
    for bad in [-1.0, -0.001] {
        assert_eq!(
            model.surface_interval_on(mins(bad), Gas::AIR),
            Err(Error::InvalidInput(Field::Duration))
        );
    }
    assert_eq!(
        model.surface_interval_on(Minutes::ZERO, Gas::OXYGEN),
        Ok(())
    );
    assert_eq!(model, before);
}

#[test]
fn moving_to_altitude_keeps_the_loading_and_changes_what_it_means() {
    // A morning dive in the sea, an hour at the surface, then up to a lake.
    let mut model = surface_model();
    model.record(m(25.0), mins(20.0), Gas::AIR).unwrap();
    model.surface_interval(mins(60.0)).unwrap();
    assert!(!model.in_decompression());
    let at_sea = model;

    model.set_environment(lake()).unwrap();
    assert_eq!(model.tissues(), at_sea.tissues());
    assert_eq!(model.oxygen(), at_sea.oxygen());
    assert_eq!(*model.environment(), lake());
    // The same loading sits closer to its limits under less atmosphere.
    assert!(model.surface_supersaturation().to_f64() > at_sea.surface_supersaturation().to_f64());
    assert!(model.ceiling_pressure() == at_sea.ceiling_pressure() || !at_sea.in_decompression());

    // A dive at the lake is shorter than for someone who lives there, and
    // shorter than the same depth back at sea level.
    let local = DecoModel::new(lake(), Variant::C, GradientFactors::default());
    assert!(limit(&model, 20.0) < limit(&local, 20.0));
    assert!(limit(&model, 20.0) < limit(&at_sea, 20.0));

    // Given long enough at the lake, the diver becomes a local.
    model.surface_interval(mins(10.0 * 24.0 * 60.0)).unwrap();
    for i in 0..COMPARTMENTS {
        close(
            model.tissues().nitrogen()[i].to_f64(),
            local.tissues().nitrogen()[i].to_f64(),
            1e-4,
        );
    }

    // And back down again.
    let mut returned = at_sea;
    returned.set_environment(lake()).unwrap();
    returned
        .set_environment(Environment::SEA_LEVEL_SALT)
        .unwrap();
    assert_eq!(returned, at_sea);
}

#[test]
fn a_loaded_diver_taken_up_too_soon_owes_decompression_there() {
    // Straight out of a no-stop dive and up to 3000 m.
    let mut model = surface_model();
    model.record(m(30.0), mins(12.0), Gas::AIR).unwrap();
    assert!(!model.in_decompression());
    let high = Environment::fresh_at_altitude(m(3000.0)).unwrap();
    assert!(!model.permits_altitude(m(3000.0)));
    model.set_environment(high).unwrap();
    assert!(model.in_decompression());
    // The reference is anchored against the new surface, and the state is one
    // a snapshot can carry.
    let snapshot = model.snapshot();
    let reference = snapshot.gradient_reference.expect("an anchor");
    assert!(reference >= high.surface_pressure());
    assert_eq!(DecoModel::restore(snapshot), Ok(model));
}

#[test]
fn a_reference_from_the_old_site_is_not_carried_to_the_new_one() {
    // Owing decompression at altitude, with an anchor shallower than sea
    // level pressure, then taken down to the sea: nothing is owed there, and
    // the anchor, which would be above the new surface, is dropped.
    let mut model = DecoModel::new(lake(), Variant::C, GradientFactors::default());
    // Days at 6.2 m: a shallow saturation that just owes a stop up here.
    model.record(m(6.2), mins(100_000.0), Gas::AIR).unwrap();
    assert!(model.in_decompression());
    let anchor = model.snapshot().gradient_reference.expect("an anchor");
    assert!(anchor < Bar::STANDARD_ATMOSPHERE, "anchor at {anchor}");

    model.set_environment(Environment::SEA_LEVEL_FRESH).unwrap();
    assert!(!model.in_decompression());
    assert_eq!(model.snapshot().gradient_reference, None);
    assert_eq!(DecoModel::restore(model.snapshot()), Ok(model));
}

#[test]
fn a_new_arrival_starts_with_the_loading_they_came_with() {
    let (variant, gf) = (Variant::C, GradientFactors::default());
    let sea = Bar::STANDARD_ATMOSPHERE;
    let arrived = |elapsed: f64| DecoModel::arrived_from(lake(), variant, gf, sea, mins(elapsed));

    // Just arrived: sea level tissues at the lake.
    let fresh = arrived(0.0).unwrap();
    let mut moved = surface_model();
    moved.set_environment(lake()).unwrap();
    assert_eq!(fresh, moved);

    // Some hours later: the same as waiting there.
    let later = arrived(360.0).unwrap();
    moved.surface_interval(mins(360.0)).unwrap();
    assert_eq!(later, moved);

    // Eventually a local.
    let local = DecoModel::new(lake(), variant, gf);
    let settled = arrived(10.0 * 24.0 * 60.0).unwrap();
    for i in 0..COMPARTMENTS {
        close(
            settled.tissues().nitrogen()[i].to_f64(),
            local.tissues().nitrogen()[i].to_f64(),
            1e-4,
        );
    }

    // No-stop time grows with time at the site. The compartment that sets it
    // has settled within the six hours, to the millisecond.
    let limits = [
        limit(&fresh, 20.0),
        limit(&later, 20.0),
        limit(&local, 20.0),
    ];
    assert!(
        limits[0] < limits[1] && limits[1] <= limits[2],
        "{limits:?}"
    );

    // Coming down from higher up works the other way: more time, not less.
    let higher = atmospheric_pressure(m(4000.0));
    let descended = DecoModel::arrived_from(lake(), variant, gf, higher, Minutes::ZERO).unwrap();
    assert!(limit(&descended, 20.0) > limit(&local, 20.0));

    assert_eq!(
        DecoModel::arrived_from(lake(), variant, gf, bar(0.05), Minutes::ZERO),
        Err(Error::InvalidInput(Field::SurfacePressure))
    );
    assert_eq!(
        DecoModel::arrived_from(lake(), variant, gf, sea, mins(-1.0)),
        Err(Error::InvalidInput(Field::Duration))
    );
}
