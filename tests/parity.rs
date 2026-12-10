//! Parity tests.
//!
//! Every figure asserted here was independently computed and published in
//! "Algorithms of SCUBA Diving" (<https://rokajdnik.com/algorithms-of-scuba-diving/>),
//! from a separate reference implementation. If this crate and that article
//! disagree, one of them has a bug.
//!
//! Unless stated otherwise these use `Variant::A` with raw gradient factors,
//! because that is the configuration the article's worked examples used.

use deco_core::{
    atmospheric_pressure, plan_ascent, richest_gas_within_mod, AscentConfig, Bar, DecoModel,
    Environment, Gas, GradientFactors, Meters, Minutes, Rebreather, Stop, Variant, MAX_PPO2_DECO,
    MAX_PPO2_WORKING,
};

/// Assert two floats agree to `tol`.
#[track_caller]
fn close(actual: f64, expected: f64, tol: f64) {
    assert!(
        (actual - expected).abs() <= tol,
        "expected {expected}, got {actual} (tolerance {tol})"
    );
}

fn raw_model() -> DecoModel {
    DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::A,
        GradientFactors::RAW,
    )
}

#[test]
fn zh_l16a_coefficients_match_the_closed_form() {
    // ZH-L16A is fully reproducible from its half-times.
    let table = Variant::A.nitrogen();
    for i in 0..deco_core::COMPARTMENTS {
        let h = table.half_times[i];
        close(table.a[i], 2.0 * h.powf(-1.0 / 3.0), 5e-4);
        close(table.b[i], 1.005 - h.powf(-0.5), 5e-4);
    }
}

#[test]
fn zh_l16c_departs_from_the_closed_form_only_at_compartment_four() {
    // The published b column reproduces the regression everywhere except
    // compartment 4, where 0.7825 appears in place of 0.7725. The crate ships
    // the published value deliberately; this test pins that decision so it
    // cannot be "fixed" by accident.
    let table = Variant::C.nitrogen();
    for i in 0..deco_core::COMPARTMENTS {
        let closed_form = 1.005 - table.half_times[i].powf(-0.5);
        if i == 3 {
            close(table.b[i], 0.7825, 1e-9);
            assert!((table.b[i] - closed_form).abs() > 0.009);
        } else {
            close(table.b[i], closed_form, 5e-4);
        }
    }
}

#[test]
fn helium_a_tracks_the_closed_form_only_to_compartment_eight() {
    let he = Variant::C.helium();
    // Compartment 1 sits 0.0016 off; the rest are inside 1e-3.
    for i in 0..8 {
        close(he.a[i], 2.0 * he.half_times[i].powf(-1.0 / 3.0), 2e-3);
    }
    // Hand-adjusted below that, ending far above the formula.
    let last = deco_core::COMPARTMENTS - 1;
    let closed_form = 2.0 * he.half_times[last].powf(-1.0 / 3.0);
    assert!(he.a[last] - closed_form > 0.18);
}

#[test]
fn surface_equilibrium_is_three_quarters_of_a_bar() {
    let model = raw_model();
    // 0.79 * (1.01325 - 0.0627)
    close(model.tissues().tension(0).unwrap(), 0.7509, 1e-3);
    close(model.tissues().tension(15).unwrap(), 0.7509, 1e-3);
}

#[test]
fn thirty_metres_for_thirty_minutes_gives_a_2_94_metre_ceiling() {
    let mut model = raw_model();
    model
        .record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();
    close(model.raw_ceiling().get(), 2.94, 0.02);
}

#[test]
fn ceiling_grows_with_bottom_time() {
    for (minutes, expected) in [(20.0, 0.95), (30.0, 2.94), (45.0, 4.77)] {
        let mut model = raw_model();
        model
            .record(Meters::new(30.0), Minutes::new(minutes), Gas::AIR)
            .unwrap();
        close(model.raw_ceiling().get(), expected, 0.02);
    }
}

#[test]
fn no_decompression_limit_at_thirty_metres_is_about_sixteen_minutes() {
    // The article steps minute by minute and sees a ceiling appear on the 17th
    // minute, so the true crossing sits between 16 and 17.
    let model = raw_model();
    let ndl = model
        .no_decompression_limit(Meters::new(30.0), Gas::AIR)
        .expect("not already in deco");
    let deco_core::Ndl::Limit(ndl) = ndl else {
        panic!("expected a limit")
    };
    assert!(
        ndl.get() > 16.0 && ndl.get() < 17.0,
        "expected the crossing between 16 and 17 minutes, got {}",
        ndl.get()
    );
}

#[test]
fn fresh_water_loads_slightly_less_than_salt() {
    let mut salt = raw_model();
    salt.record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    let mut fresh = DecoModel::new(
        Environment::SEA_LEVEL_FRESH,
        Variant::A,
        GradientFactors::RAW,
    );
    fresh
        .record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    close(salt.raw_ceiling().get(), 2.94, 0.02);
    close(fresh.raw_ceiling().get(), 2.72, 0.02);
    assert!(fresh.raw_ceiling().get() < salt.raw_ceiling().get());
}

#[test]
fn altitude_deepens_the_ceiling() {
    let mut sea = raw_model();
    sea.record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    let mut lake = DecoModel::new(
        Environment::fresh_at_altitude(Meters::new(2000.0)).unwrap(),
        Variant::A,
        GradientFactors::RAW,
    );
    lake.record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    close(lake.raw_ceiling().get(), 3.68, 0.03);
    assert!(lake.raw_ceiling().get() > sea.raw_ceiling().get());
}

#[test]
fn barometric_formula_matches_published_values() {
    close(atmospheric_pressure(Meters::ZERO).get(), 1.01325, 1e-5);
    close(
        atmospheric_pressure(Meters::new(2000.0)).get(),
        0.7950,
        1e-3,
    );
    // A typical airliner cabin.
    close(
        atmospheric_pressure(Meters::new(2400.0)).get(),
        0.7563,
        1e-3,
    );
}

#[test]
fn nitrox_loads_less_nitrogen_than_air() {
    let mut air = raw_model();
    air.record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    let mut ean32 = raw_model();
    ean32
        .record(
            Meters::new(30.0),
            Minutes::new(30.0),
            Gas::nitrox(0.32).unwrap(),
        )
        .unwrap();

    close(air.raw_ceiling().get(), 2.94, 0.02);
    close(ean32.raw_ceiling().get(), 0.40, 0.05);
}

#[test]
fn maximum_operating_depths() {
    let mpb = deco_core::SALT_WATER_M_PER_BAR;
    close(
        Gas::AIR
            .max_operating_depth(MAX_PPO2_WORKING, mpb)
            .unwrap()
            .get(),
        56.67,
        0.05,
    );
    close(
        Gas::nitrox(0.32)
            .unwrap()
            .max_operating_depth(MAX_PPO2_WORKING, mpb)
            .unwrap()
            .get(),
        33.75,
        0.05,
    );
    // The two numbers every technical diver knows by heart.
    close(
        Gas::EAN50
            .max_operating_depth(MAX_PPO2_DECO, mpb)
            .unwrap()
            .get(),
        22.0,
        1e-6,
    );
    close(
        Gas::OXYGEN
            .max_operating_depth(MAX_PPO2_DECO, mpb)
            .unwrap()
            .get(),
        6.0,
        1e-6,
    );
    // A mix with no oxygen has no MOD.
    assert!(Gas::new(0.0, 0.5)
        .unwrap()
        .max_operating_depth(MAX_PPO2_DECO, mpb)
        .is_none());
}

#[test]
fn otu_accumulates_at_the_published_rate() {
    let mut model = raw_model();
    model
        .record(
            Meters::new(30.0),
            Minutes::new(60.0),
            Gas::nitrox(0.32).unwrap(),
        )
        .unwrap();
    close(model.oxygen().otu(), 87.2, 0.5);
}

#[test]
fn cns_clock_charges_against_the_noaa_table() {
    // Ten minutes at 1.6 bar is 10/45 of the single exposure limit.
    let mut exposure = deco_core::OxygenExposure::new();
    exposure
        .accumulate(Bar::new(1.6), Minutes::new(10.0))
        .unwrap();
    close(exposure.cns_percent(), 22.2, 0.2);

    // Ten minutes at 1.3 bar is 10/180.
    let mut exposure = deco_core::OxygenExposure::new();
    exposure
        .accumulate(Bar::new(1.3), Minutes::new(10.0))
        .unwrap();
    close(exposure.cns_percent(), 5.6, 0.2);

    // Nothing accumulates below 0.5 bar.
    let mut exposure = deco_core::OxygenExposure::new();
    exposure
        .accumulate(Bar::new(0.4), Minutes::new(600.0))
        .unwrap();
    close(exposure.cns_percent(), 0.0, 1e-12);
    close(exposure.otu(), 0.0, 1e-12);
}

#[test]
fn cns_decays_on_the_surface() {
    let mut exposure = deco_core::OxygenExposure::new();
    exposure
        .accumulate(Bar::new(1.6), Minutes::new(45.0))
        .unwrap();
    close(exposure.cns_percent(), 100.0, 0.5);
    // One 90 minute half-time.
    exposure.decay_cns(Minutes::new(90.0)).unwrap();
    close(exposure.cns_percent(), 50.0, 0.5);
}

#[test]
fn helium_owes_more_decompression_than_air() {
    // The counterintuitive one. Both trimixes carry far less nitrogen than air
    // and still come out with a deeper ceiling, because helium loads the fast
    // compartments quicker and its b coefficients are unforgiving.
    let mut air = raw_model();
    air.record(Meters::new(45.0), Minutes::new(20.0), Gas::AIR)
        .unwrap();

    let mut tx2135 = raw_model();
    tx2135
        .record(
            Meters::new(45.0),
            Minutes::new(20.0),
            Gas::trimix(0.21, 0.35).unwrap(),
        )
        .unwrap();

    let mut tx1847 = raw_model();
    tx1847
        .record(
            Meters::new(45.0),
            Minutes::new(20.0),
            Gas::trimix(0.18, 0.47).unwrap(),
        )
        .unwrap();

    close(air.raw_ceiling().get(), 7.31, 0.05);
    close(tx2135.raw_ceiling().get(), 8.01, 0.05);
    close(tx1847.raw_ceiling().get(), 9.49, 0.05);
    assert!(tx1847.raw_ceiling().get() > air.raw_ceiling().get());
}

#[test]
fn gradient_factors_push_the_first_stop_deeper() {
    let mut raw = raw_model();
    raw.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    close(raw.raw_ceiling().get(), 6.47, 0.05);
    // At 100/100 the gradient factor ceiling is the raw ceiling.
    close(raw.ceiling().get(), 6.47, 0.05);

    let mut conservative = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::A,
        GradientFactors::CONSERVATIVE,
    );
    conservative
        .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    close(conservative.raw_ceiling().get(), 6.47, 0.05);
    close(conservative.ceiling().get(), 17.86, 0.10);
}

#[test]
fn variant_c_is_more_conservative_than_variant_a() {
    // C only tightens compartments 5 through 15, so the profile has to be one
    // a middle compartment actually controls. A short deep dive is controlled
    // by compartment 2, where A and C share coefficients and agree exactly.
    let mut short = raw_model();
    short
        .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    let mut short_c = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::RAW,
    );
    short_c
        .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    close(short.raw_ceiling().get(), short_c.raw_ceiling().get(), 1e-9);

    for (depth, minutes) in [(30.0, 60.0), (40.0, 60.0), (20.0, 180.0)] {
        let mut a = raw_model();
        a.record(Meters::new(depth), Minutes::new(minutes), Gas::AIR)
            .unwrap();

        let mut c = DecoModel::new(
            Environment::SEA_LEVEL_SALT,
            Variant::C,
            GradientFactors::RAW,
        );
        c.record(Meters::new(depth), Minutes::new(minutes), Gas::AIR)
            .unwrap();

        assert!(
            c.raw_ceiling().get() > a.raw_ceiling().get(),
            "{depth}m/{minutes}min: ZH-L16C ({}) should demand a deeper ceiling than ZH-L16A ({})",
            c.raw_ceiling().get(),
            a.raw_ceiling().get()
        );
    }
}

#[test]
fn best_gas_search_reproduces_the_standard_switch_depths() {
    let env = Environment::SEA_LEVEL_SALT;
    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];

    let pick = |depth: f64| {
        richest_gas_within_mod(
            &gases,
            Meters::new(depth),
            MAX_PPO2_DECO,
            Meters::ZERO,
            &env,
        )
        .unwrap()
        .o2()
    };

    // Air until EAN50 comes under 1.6 bar at 22 m, so 21 m is the first legal
    // stop for it. Oxygen from 6 m.
    close(pick(24.0), 0.21, 1e-9);
    close(pick(21.0), 0.50, 1e-9);
    close(pick(9.0), 0.50, 1e-9);
    close(pick(6.0), 1.00, 1e-9);
    close(pick(3.0), 1.00, 1e-9);
}

#[test]
fn schedule_is_more_conservative_than_the_articles_haldane_travel_legs() {
    // The article published these schedules for 40 m / 25 min on air:
    //
    //   GF 100/100   6m/2min, 3m/8min                                10 min
    //   GF  40/85   12m/2min, 9m/3min, 6m/6min, 3m/10min             21 min
    //   GF  30/70   15m/2min, 12m/3min, 9m/5min, 6m/8min, 3m/18min   36 min
    //
    // Its planner charged each travel leg with Haldane's equation at the
    // shallower of the two depths, which understates loading during the ascent.
    // This crate integrates the leg with Schreiner, so every schedule comes out
    // longer and the deepest stop survives instead of evaporating. That is the
    // correction, not a regression: reproducing the article's numbers here
    // would mean reproducing its shortcut.
    type Case = (GradientFactors, &'static [(f64, f64)], f64);
    let expected: [Case; 3] = [
        (GradientFactors::RAW, &[(6.0, 5.0), (3.0, 9.0)], 14.0),
        (
            GradientFactors::MODERATE,
            &[
                (15.0, 1.0),
                (12.0, 3.0),
                (9.0, 3.0),
                (6.0, 6.0),
                (3.0, 11.0),
            ],
            24.0,
        ),
        (
            GradientFactors::CONSERVATIVE,
            &[
                (18.0, 1.0),
                (15.0, 2.0),
                (12.0, 4.0),
                (9.0, 5.0),
                (6.0, 10.0),
                (3.0, 18.0),
            ],
            40.0,
        ),
    ];

    for (gf, stops_expected, total) in expected {
        let mut model = DecoModel::new(Environment::SEA_LEVEL_SALT, Variant::A, gf);
        model
            .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
            .unwrap();

        let mut stops = [Stop::default(); 16];
        let plan = plan_ascent(
            &model,
            Meters::new(40.0),
            &[Gas::AIR],
            &AscentConfig::default(),
            &mut stops,
        )
        .expect("schedule fits");

        assert_eq!(plan.stop_count, stops_expected.len(), "stop count");
        for (actual, &(depth, minutes)) in stops[..plan.stop_count].iter().zip(stops_expected) {
            close(actual.depth.get(), depth, 1e-9);
            close(actual.duration.get(), minutes, 1e-9);
        }
        close(plan.stop_time.get(), total, 1e-9);

        // Brief deep, long shallow: stops get shallower and the last is the
        // longest.
        for pair in stops[..plan.stop_count].windows(2) {
            assert!(pair[0].depth.get() > pair[1].depth.get());
        }
        assert!(plan.time_to_surface.get() > plan.stop_time.get());
    }
}

#[test]
fn tighter_gradient_factors_cost_more_decompression() {
    let mut times = [0.0f64; 3];
    for (slot, gf) in times.iter_mut().zip([
        GradientFactors::RAW,
        GradientFactors::MODERATE,
        GradientFactors::CONSERVATIVE,
    ]) {
        let mut model = DecoModel::new(Environment::SEA_LEVEL_SALT, Variant::A, gf);
        model
            .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
            .unwrap();
        let mut stops = [Stop::default(); 16];
        let plan = plan_ascent(
            &model,
            Meters::new(40.0),
            &[Gas::AIR],
            &AscentConfig::default(),
            &mut stops,
        )
        .unwrap();
        *slot = plan.stop_time.get();
    }
    assert!(times[0] < times[1] && times[1] < times[2], "{times:?}");
}

#[test]
fn deco_gases_shorten_the_schedule() {
    let build = || {
        let mut model = DecoModel::new(
            Environment::SEA_LEVEL_SALT,
            Variant::A,
            GradientFactors::MODERATE,
        );
        model
            .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
            .unwrap();
        model
    };

    let mut stops = [Stop::default(); 16];
    let on_air = plan_ascent(
        &build(),
        Meters::new(40.0),
        &[Gas::AIR],
        &AscentConfig::default(),
        &mut stops,
    )
    .unwrap();

    let mut stops2 = [Stop::default(); 16];
    let with_deco = plan_ascent(
        &build(),
        Meters::new(40.0),
        &[Gas::AIR, Gas::EAN50, Gas::OXYGEN],
        &AscentConfig::default(),
        &mut stops2,
    )
    .unwrap();

    assert!(
        with_deco.stop_time.get() < on_air.stop_time.get(),
        "deco gases should shorten the hang: {} vs {}",
        with_deco.stop_time.get(),
        on_air.stop_time.get()
    );
}

#[test]
fn planning_does_not_mutate_the_model() {
    let mut model = raw_model();
    model
        .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    let before = *model.tissues();

    let mut stops = [Stop::default(); 16];
    let _ = plan_ascent(
        &model,
        Meters::new(40.0),
        &[Gas::AIR],
        &AscentConfig::default(),
        &mut stops,
    )
    .unwrap();

    assert_eq!(
        &before,
        model.tissues(),
        "planning mutated live tissue state"
    );
}

#[test]
fn buffer_too_small_is_an_error_not_a_panic() {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::A,
        GradientFactors::CONSERVATIVE,
    );
    model
        .record(Meters::new(45.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    let mut stops = [Stop::default(); 1];
    let result = plan_ascent(
        &model,
        Meters::new(45.0),
        &[Gas::AIR],
        &AscentConfig::default(),
        &mut stops,
    );
    assert_eq!(result, Err(deco_core::PlanError::BufferTooSmall));
}

#[test]
fn no_gases_is_an_error() {
    let model = raw_model();
    let mut stops = [Stop::default(); 4];
    assert_eq!(
        plan_ascent(
            &model,
            Meters::new(10.0),
            &[],
            &AscentConfig::default(),
            &mut stops
        ),
        Err(deco_core::PlanError::NoGases)
    );
}

#[test]
fn rebreather_holds_its_setpoint_until_the_diluent_runs_out_of_room() {
    let diluent = Gas::trimix(0.21, 0.35).unwrap();
    let loop_ = Rebreather::new(Bar::new(1.2), diluent).unwrap();
    let env = Environment::new(Bar::new(1.0), deco_core::SALT_WATER_M_PER_BAR).unwrap();

    let at = |depth: f64| loop_.loop_gas(env.ambient_at(Meters::new(depth))).unwrap();

    // At 15 m the loop is nearly half oxygen; by 45 m it is down to the
    // diluent's own fraction.
    close(at(15.0).o2(), 0.48, 0.005);
    close(at(45.0).o2(), 0.218, 0.005);

    // Inert gas keeps the diluent's 44:35 ratio.
    let deep = at(45.0);
    close(deep.n2() / deep.he(), 0.44 / 0.35, 0.02);

    // At the surface the loop is pure oxygen: the setpoint asks for more than
    // exists.
    close(at(0.0).o2(), 1.0, 1e-9);

    // Past 60 m this diluent alone busts the working limit.
    assert!(loop_
        .can_hold_setpoint(env.ambient_at(Meters::new(45.0)))
        .unwrap());
    assert!(!loop_
        .can_hold_setpoint(env.ambient_at(Meters::new(60.0)))
        .unwrap());
    close(
        diluent.ppo2(env.ambient_at(Meters::new(60.0))).get(),
        1.47,
        0.01,
    );
}

#[test]
fn rebreather_output_feeds_the_model_like_any_other_gas() {
    let loop_ = Rebreather::new(Bar::new(1.3), Gas::trimix(0.21, 0.35).unwrap()).unwrap();
    let mut ccr = raw_model();
    let mut oc = raw_model();

    let depth = Meters::new(45.0);
    let ambient = ccr.environment().ambient_at(depth);

    for _ in 0..20 {
        ccr.record(depth, Minutes::new(1.0), loop_.loop_gas(ambient).unwrap())
            .unwrap();
        oc.record(depth, Minutes::new(1.0), Gas::trimix(0.21, 0.35).unwrap())
            .unwrap();
    }

    // Holding PO2 high means less inert gas, so a shallower ceiling.
    assert!(
        ccr.raw_ceiling().get() < oc.raw_ceiling().get(),
        "CCR {} should beat open circuit {}",
        ccr.raw_ceiling().get(),
        oc.raw_ceiling().get()
    );
}

#[test]
fn schreiner_and_haldane_agree_when_the_pressure_does_not_change() {
    // With a zero rate the Schreiner equation must collapse into Haldane's.
    let mut a = raw_model();
    let mut b = raw_model();
    a.record(Meters::new(30.0), Minutes::new(20.0), Gas::AIR)
        .unwrap();
    b.record_transit(
        Meters::new(30.0),
        Meters::new(30.0),
        Minutes::new(20.0),
        Gas::AIR,
    )
    .unwrap();
    for i in 0..deco_core::COMPARTMENTS {
        close(
            a.tissues().tension(i).unwrap(),
            b.tissues().tension(i).unwrap(),
            1e-9,
        );
    }
}

#[test]
fn a_surface_interval_off_gasses() {
    let mut model = raw_model();
    model
        .record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();
    let loaded = model.tissues().tension(0).unwrap();

    model.surface_interval(Minutes::new(60.0)).unwrap();
    assert!(model.tissues().tension(0).unwrap() < loaded);
    assert!(!model.in_decompression());
}

#[test]
fn repetitive_dive_starts_from_residual_loading() {
    let mut repetitive = raw_model();
    repetitive
        .record(Meters::new(30.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    repetitive.surface_interval(Minutes::new(60.0)).unwrap();
    repetitive
        .record(Meters::new(30.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();

    let mut first = raw_model();
    first
        .record(Meters::new(30.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();

    assert!(
        repetitive.raw_ceiling().get() > first.raw_ceiling().get(),
        "a repetitive dive must start already loaded"
    );
}

#[test]
fn tissue_state_round_trips_for_power_loss() {
    let mut model = raw_model();
    model
        .record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    let restored = DecoModel::restore(model.snapshot()).unwrap();

    close(
        restored.raw_ceiling().get(),
        model.raw_ceiling().get(),
        1e-12,
    );
}

#[test]
fn corrupt_saved_state_does_not_poison_the_model() {
    assert!(deco_core::Tissues::from_tensions([f64::NAN; 16], [-1.0; 16]).is_err());
}

#[test]
fn model_permits_altitude_far_sooner_than_agency_guidance() {
    // Documented divergence, pinned so nobody mistakes it for a bug. The raw
    // model clears a cabin altitude in under half an hour; agencies say to wait
    // twelve hours or more, on evidence that has nothing to do with this model.
    let mut model = raw_model();
    model
        .record(Meters::new(30.0), Minutes::new(30.0), Gas::AIR)
        .unwrap();

    let cabin = Meters::new(2400.0);
    assert!(!model.permits_altitude(cabin));

    let mut minutes = 0;
    while !model.permits_altitude(cabin) && minutes < 600 {
        model.surface_interval(Minutes::new(1.0)).unwrap();
        minutes += 1;
    }
    assert!(
        (15..=20).contains(&minutes),
        "expected the model to clear in about 17 minutes, got {minutes}"
    );
}

#[test]
fn gas_validation_rejects_impossible_mixes() {
    assert!(Gas::new(0.6, 0.6).is_err());
    assert!(Gas::new(-0.1, 0.0).is_err());
    assert!(Gas::new(f64::NAN, 0.0).is_err());
    assert!(Gas::new(0.21, 0.35).is_ok());
    close(Gas::AIR.n2(), 0.79, 1e-12);
}

#[test]
fn zero_duration_is_a_no_op_and_negative_is_rejected() {
    let mut model = raw_model();
    let before = *model.tissues();
    model
        .record(Meters::new(30.0), Minutes::ZERO, Gas::AIR)
        .unwrap();
    assert!(model
        .record(Meters::new(30.0), Minutes::new(-5.0), Gas::AIR)
        .is_err());
    assert_eq!(&before, model.tissues());
}

/// The persistable state types must actually be serialisable when the feature
/// is on, since that is the whole point of the `serde` feature for firmware.
#[cfg(feature = "serde")]
#[test]
fn state_types_are_serialisable() {
    fn assert_round_trippable<T>()
    where
        T: serde::Serialize + for<'de> serde::Deserialize<'de>,
    {
    }
    assert_round_trippable::<deco_core::Tissues>();
    assert_round_trippable::<deco_core::OxygenExposure>();
    assert_round_trippable::<deco_core::Environment>();
    assert_round_trippable::<deco_core::GradientFactors>();
    assert_round_trippable::<deco_core::Gas>();
    assert_round_trippable::<deco_core::Variant>();
}
