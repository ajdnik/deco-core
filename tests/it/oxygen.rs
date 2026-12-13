//! The oxygen clocks beyond the table, in the water, and across days.

use crate::common::*;
use deco_core::*;

#[test]
fn the_clock_limit_is_the_table_up_to_its_end() {
    for tenth in 0..=160 {
        let pressure = Bar::new(f64::from(tenth) / 100.0);
        assert_eq!(
            cns_clock_limit_minutes(pressure),
            cns_limit_minutes(pressure)
        );
    }
    assert_eq!(cns_clock_limit_minutes(Bar::new(f64::NAN)), None);
    assert_eq!(cns_clock_limit_minutes(Bar::new(f64::INFINITY)), None);
}

#[test]
fn past_the_table_the_limit_continues_its_last_segment() {
    // 120 minutes at 1.5 bar, 45 at 1.6: each further 0.1 bar multiplies by
    // 45 / 120.
    let limit = |p: f64| cns_clock_limit_minutes(Bar::new(p)).unwrap().get();
    let ratio = 45.0 / 120.0;
    close(limit(1.7), 45.0 * ratio, 1e-9);
    close(limit(1.8), 45.0 * ratio * ratio, 1e-9);
    close(limit(2.0), 45.0 * ratio.powi(4), 1e-9);
    // The continuation passes through the node before the last one too: it
    // is the last segment's own line in the logarithm.
    close(45.0 / ratio, 120.0, 1e-12);

    // It only ever falls, never below one second, and stays finite.
    let mut previous = limit(1.6);
    for hundredth in 161..=400 {
        let now = limit(f64::from(hundredth) / 100.0);
        assert!(now <= previous && now >= 1.0 / 60.0);
        previous = now;
    }
    assert_eq!(limit(3.0), 1.0 / 60.0);
    assert_eq!(limit(1e6), 1.0 / 60.0);
    assert_eq!(limit(f64::MAX), 1.0 / 60.0);
}

#[test]
fn the_clock_charges_what_its_limit_says() {
    let mut exposure = OxygenExposure::new();
    exposure
        .accumulate(Bar::new(1.8), Minutes::new(1.0))
        .unwrap();
    let limit = cns_clock_limit_minutes(Bar::new(1.8)).unwrap().get();
    close(exposure.cns_percent(), 100.0 / limit, 1e-9);
    // More than twice what the 1.6 bar rate would have charged.
    assert!(exposure.cns_percent() > 2.0 * 100.0 / 45.0);

    // An absurd pressure fills the clock without breaking it.
    let mut model = surface_model();
    model
        .record(Meters::new(300.0), Minutes::new(1.0), Gas::OXYGEN)
        .unwrap();
    assert!(model.oxygen().cns_percent().is_finite());
    assert!(model.oxygen().cns_percent() > 1000.0);
}

#[test]
fn the_cns_clock_recovers_in_the_water_below_half_a_bar() {
    // Twenty minutes at 30 m on EAN32 charges the clock.
    let ean32 = Gas::nitrox(0.32).unwrap();
    let mut model = surface_model();
    model
        .record(Meters::new(30.0), Minutes::new(20.0), ean32)
        .unwrap();
    let charged = model.oxygen().cns_percent();
    let otu = model.oxygen().otu();
    assert!(charged > 5.0);

    // Ninety minutes at 5 m on air, 0.32 bar of oxygen: one half-time.
    model
        .record(Meters::new(5.0), Minutes::new(90.0), Gas::AIR)
        .unwrap();
    close(model.oxygen().cns_percent(), charged / 2.0, 1e-9);
    // OTU does not recover.
    assert_eq!(model.oxygen().otu(), otu);

    // Just above the threshold nothing recovers: the clock is being charged.
    let mut above = surface_model();
    above
        .record(Meters::new(30.0), Minutes::new(20.0), ean32)
        .unwrap();
    let before = above.oxygen().cns_percent();
    above
        .record(Meters::new(6.0), Minutes::new(90.0), ean32)
        .unwrap();
    assert!(above.oxygen().cns_percent() >= before);

    // The same holds on a slow leg through shallow water, and at a pressure.
    let mut leg = surface_model();
    leg.record(Meters::new(30.0), Minutes::new(20.0), ean32)
        .unwrap();
    let before = leg.oxygen().cns_percent();
    leg.record_transit(
        Meters::new(10.0),
        Meters::ZERO,
        Minutes::new(90.0),
        Gas::AIR,
    )
    .unwrap();
    close(leg.oxygen().cns_percent(), before / 2.0, 1e-9);
    leg.record_pressure(Bar::new(1.2), Minutes::new(90.0), Gas::AIR)
        .unwrap();
    close(leg.oxygen().cns_percent(), before / 4.0, 1e-9);
}

#[test]
fn a_day_in_a_habitat_does_not_run_the_clock_away() {
    // A working hour at 1.3 bar, then twenty-three hours on air at 9 m.
    let ccr = Rebreather::new(Bar::new(1.3), Gas::AIR).unwrap();
    let mut model = surface_model();
    model
        .record_loop(Meters::new(30.0), Minutes::new(60.0), &ccr)
        .unwrap();
    let after_work = model.oxygen().cns_percent();
    close(after_work, 100.0 * 60.0 / 180.0, 1e-9);
    model
        .record(Meters::new(9.0), Minutes::new(23.0 * 60.0), Gas::AIR)
        .unwrap();
    assert!(model.oxygen().cns_percent() < 0.01);
}

#[test]
fn a_surface_interval_still_halves_the_clock_every_ninety_minutes() {
    let mut model = loaded();
    let before = *model.oxygen();
    model.surface_interval(Minutes::new(90.0)).unwrap();
    close(
        model.oxygen().cns_percent(),
        before.cns_percent() / 2.0,
        1e-12,
    );
    assert_eq!(model.oxygen().otu(), before.otu());
}

#[test]
fn a_leg_is_charged_like_the_same_leg_in_small_steps() {
    // A fast descent on EAN50 through the steep end of the table and past it.
    let (from, to, minutes) = (0.0, 30.0, 3.0);
    let mut leg = surface_model();
    leg.record_transit(
        Meters::new(from),
        Meters::new(to),
        Minutes::new(minutes),
        Gas::EAN50,
    )
    .unwrap();

    let pieces = 3000;
    let mut stepped = surface_model();
    for i in 0..pieces {
        let mid = from + (to - from) * (f64::from(i) + 0.5) / f64::from(pieces);
        stepped
            .record(
                Meters::new(mid),
                Minutes::new(minutes / f64::from(pieces)),
                Gas::EAN50,
            )
            .unwrap();
    }
    let (fine, sliced) = (stepped.oxygen().cns_percent(), leg.oxygen().cns_percent());
    assert!(
        (sliced - fine).abs() < 0.05 * fine,
        "{sliced} against {fine}"
    );
    close(leg.oxygen().otu(), stepped.oxygen().otu(), 0.02);

    // Charging the whole leg at its mean pressure, as before, falls well
    // short: the mean is 1.26 bar, and the leg ends at 2 bar.
    let mut at_mean = OxygenExposure::new();
    at_mean
        .accumulate(Bar::new(0.5 * 2.5066), Minutes::new(minutes))
        .unwrap();
    assert!(at_mean.cns_percent() < 0.5 * fine);
}

#[test]
fn otu_can_be_started_again_for_a_new_day() {
    let mut model = loaded();
    let before = model;
    assert!(model.oxygen().otu() > 0.0);
    model.reset_otu();
    assert_eq!(model.oxygen().otu(), 0.0);
    assert_eq!(model.oxygen().cns_percent(), before.oxygen().cns_percent());
    assert_eq!(model.tissues(), before.tissues());

    let mut exposure = OxygenExposure::new();
    exposure
        .accumulate(Bar::new(1.0), Minutes::new(60.0))
        .unwrap();
    close(exposure.otu(), 60.0, 1e-9);
    let cns = exposure.cns_percent();
    exposure.reset_otu();
    assert_eq!((exposure.otu(), exposure.cns_percent()), (0.0, cns));
}

#[test]
fn repex_limits_are_hamiltons_table() {
    // Hamilton, SPUMS Journal 27(1) 1997, Table 1: total OTU by days.
    let table = [
        850.0, 1400.0, 1860.0, 2100.0, 2300.0, 2520.0, 2660.0, 2800.0, 2970.0, 3100.0, 3300.0,
        3600.0, 3900.0, 4200.0, 4500.0,
    ];
    // The same table's daily increases, which the totals must add up from.
    let increases = [
        850.0, 550.0, 460.0, 240.0, 200.0, 220.0, 140.0, 140.0, 170.0, 130.0, 200.0, 300.0, 300.0,
        300.0, 300.0,
    ];
    let mut running = 0.0;
    for (day, (total, increase)) in (1u32..).zip(table.iter().zip(increases)) {
        running += increase;
        assert_eq!(repex_otu_limit(day), Some(*total), "day {day}");
        assert_eq!(running, *total, "day {day} adds up");
    }
    // Past the table: 300 a day, the level it settles at.
    assert_eq!(repex_otu_limit(16), Some(4800.0));
    assert_eq!(repex_otu_limit(30), Some(4500.0 + 15.0 * 300.0));
    assert_eq!(repex_otu_limit(0), None);
    assert!(repex_otu_limit(u32::MAX).is_some_and(f64::is_finite));
    // More days never allow less in total, nor more per day.
    for day in 1..40 {
        let (now, next) = (
            repex_otu_limit(day).unwrap(),
            repex_otu_limit(day + 1).unwrap(),
        );
        assert!(next > now);
        assert!(next / f64::from(day + 1) <= now / f64::from(day));
    }
}

#[test]
fn daily_limits_are_the_noaa_table() {
    // NOAA Diving Manual (1991) Table 15-1, from Hamilton's Table 2:
    // (ppO2, single exposure, any 24 hours).
    let table = [
        (1.6, 45.0, 150.0),
        (1.5, 120.0, 180.0),
        (1.4, 150.0, 180.0),
        (1.3, 180.0, 210.0),
        (1.2, 210.0, 240.0),
        (1.1, 240.0, 270.0),
        (1.0, 300.0, 300.0),
        (0.9, 360.0, 360.0),
        (0.8, 450.0, 450.0),
        (0.7, 570.0, 570.0),
        (0.6, 720.0, 720.0),
    ];
    for (pressure, single, daily) in table {
        let pressure = Bar::new(pressure);
        assert_eq!(cns_limit_minutes(pressure), Some(Minutes::new(single)));
        assert_eq!(cns_daily_limit_minutes(pressure), Some(Minutes::new(daily)));
    }
    // Between entries it interpolates, and it is never shorter than a single
    // exposure or longer at a higher pressure.
    close(
        cns_daily_limit_minutes(Bar::new(1.55)).unwrap().get(),
        165.0,
        1e-9,
    );
    let mut previous = f64::INFINITY;
    for hundredth in 50..=200 {
        let pressure = Bar::new(f64::from(hundredth) / 100.0);
        let daily = cns_daily_limit_minutes(pressure).unwrap();
        assert!(daily >= cns_limit_minutes(pressure).unwrap());
        assert!(daily.get() <= previous);
        previous = daily.get();
    }
    // The same ends as the single-exposure lookup.
    assert_eq!(cns_daily_limit_minutes(Bar::new(0.49)), None);
    assert_eq!(
        cns_daily_limit_minutes(Bar::new(0.5)),
        Some(Minutes::new(720.0))
    );
    assert_eq!(
        cns_daily_limit_minutes(Bar::new(2.0)),
        Some(Minutes::new(150.0))
    );
    assert_eq!(cns_daily_limit_minutes(Bar::new(f64::NAN)), None);
}
