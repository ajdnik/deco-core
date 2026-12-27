//! Worked figures from Erik C. Baker's papers.
//!
//! Baker introduced gradient factors and wrote the most widely read
//! explanations of the Bühlmann model's arithmetic. Every reference value
//! here is transcribed from one of three papers:
//!
//! - "Understanding M-values" (1998), Tables 1 to 4: Bühlmann's ZH-L16
//!   coefficients restated as Workman-style surfacing M-values and slopes.
//! - "Introductory Deco Lessons": a worked Schreiner equation example and
//!   the alveolar water vapour pressure.
//! - "Clearing Up The Confusion About Deep Stops" (1998): the M-value,
//!   tolerated ambient pressure and gradient factor slope equations.
//!
//! Baker works in two pressure systems. In msw, sea level is 10 msw = 1.0 bar.
//! In fsw, sea level is 33 fsw = 1 atm = 1.01325 bar.

use crate::common::*;

use deco_core::{Bar, COMPARTMENTS, DecoModel, Environment, GradientFactors, Meters, Variant};

/// Two steps of a gas fraction, gradient factor or `b`, held to 2^-31.
const FRACTION_STEP: f64 = 1e-9;

/// Baker's fsw: 33 fsw is one standard atmosphere.
const BAR_PER_FSW: f64 = 1.013_25 / 33.0;

/// Workman's surfacing M-value `M0`, in msw (sea level 1.0 bar), rounded to
/// Baker's one decimal place. `M0 = a + P_surface / b`.
fn m0_msw(a: f64, b: f64) -> f64 {
    ((a + 1.0 / b) * 100.0).round() / 10.0
}

/// The same in fsw, with sea level at 1.01325 bar.
fn m0_fsw(a: f64, b: f64) -> f64 {
    ((a + 1.013_25 / b) / BAR_PER_FSW * 10.0).round() / 10.0
}

/// Workman's slope `ΔM = 1 / b`, rounded to Baker's four decimal places.
fn slope(b: f64) -> f64 {
    ((1.0 / b) * 10_000.0).round() / 10_000.0
}

/// "Understanding M-values" Table 2 (msw) and Table 1 (fsw), Bühlmann ZH-L16
/// nitrogen, compartments 1b (5.0 min) to 16: (C M0 msw, C M0 fsw, slope).
/// Baker prints one slope column for A, B and C; it is C's.
const BAKER_ZHL16C_N2: [(f64, f64, f64); COMPARTMENTS] = [
    (29.6, 97.3, 1.7928),
    (25.4, 83.2, 1.5352),
    (22.5, 73.8, 1.3847),
    (20.3, 66.8, 1.2780),
    (18.5, 60.8, 1.2306),
    (16.9, 55.6, 1.1857),
    (15.9, 52.3, 1.1504),
    (15.2, 50.1, 1.1223),
    (14.7, 48.5, 1.0999),
    (14.3, 47.2, 1.0844),
    (14.0, 46.1, 1.0731),
    (13.7, 45.1, 1.0635),
    (13.4, 44.1, 1.0552),
    (13.1, 43.1, 1.0478),
    (12.9, 42.4, 1.0414),
    (12.7, 41.8, 1.0359),
];

/// The same tables, ZH-L16A column, compartments 1 (4.0 min) and 2 to 16:
/// (A M0 msw, A M0 fsw).
const BAKER_ZHL16A_N2: [(f64, f64); COMPARTMENTS] = [
    (32.4, 106.4),
    (25.4, 83.2),
    (22.5, 73.8),
    (20.3, 66.8),
    (19.0, 62.3),
    (17.8, 58.5),
    (16.8, 55.2),
    (15.9, 52.3),
    (15.2, 49.9),
    (14.6, 48.2),
    (14.2, 46.8),
    (13.9, 45.6),
    (13.5, 44.5),
    (13.2, 43.5),
    (12.9, 42.6),
    (12.7, 41.8),
];

/// The same tables, ZH-L16B column, compartments 1b (5.0 min) and 2 to 16:
/// (B M0 msw, B M0 fsw).
const BAKER_ZHL16B_N2: [(f64, f64); COMPARTMENTS] = [
    (29.6, 97.3),
    (25.4, 83.2),
    (22.5, 73.8),
    (20.3, 66.8),
    (19.0, 62.3),
    (17.5, 57.4),
    (16.5, 54.1),
    (15.7, 51.7),
    (15.2, 49.9),
    (14.6, 48.2),
    (14.2, 46.8),
    (13.9, 45.6),
    (13.4, 44.1),
    (13.2, 43.5),
    (12.9, 42.6),
    (12.7, 41.8),
];

/// "Understanding M-values" Table 4 (msw) and Table 3 (fsw), Bühlmann ZH-L16A
/// helium, compartments 1b (1.88 min) and 2 to 16: (M0 msw, M0 fsw, slope).
const BAKER_ZHL16A_HE: [(f64, f64, f64); COMPARTMENTS] = [
    (37.2, 121.9, 2.0964),
    (31.2, 102.5, 1.7400),
    (27.2, 89.4, 1.5321),
    (24.3, 79.7, 1.3845),
    (22.4, 73.6, 1.3189),
    (20.8, 68.2, 1.2568),
    (19.4, 63.7, 1.2079),
    (18.2, 59.8, 1.1692),
    (17.4, 57.1, 1.1419),
    (16.8, 55.1, 1.1232),
    (16.4, 54.0, 1.1115),
    (16.2, 53.3, 1.1022),
    (16.1, 53.1, 1.0963),
    (16.1, 52.8, 1.0904),
    (16.0, 52.6, 1.0850),
    (15.9, 52.3, 1.0791),
];

#[test]
fn zh_l16c_nitrogen_m_values_match_baker() {
    let table = n2_table(Variant::C);
    for (i, &(msw, fsw, expected_slope)) in BAKER_ZHL16C_N2.iter().enumerate() {
        let (a, b) = (table.a[i], table.b[i]);
        assert_eq!(m0_msw(a, b), msw, "compartment {} M0 (msw)", i + 1);
        assert_eq!(m0_fsw(a, b), fsw, "compartment {} M0 (fsw)", i + 1);
        assert_eq!(slope(b), expected_slope, "compartment {} slope", i + 1);
    }
}

/// ZH-L16B matches every row of Baker's B column. Its half-times and slopes are
/// C's, and so is its helium.
#[test]
fn zh_l16b_nitrogen_m_values_match_baker() {
    let (table, computers) = (n2_table(Variant::B), n2_table(Variant::C));
    for (i, &(msw, fsw)) in BAKER_ZHL16B_N2.iter().enumerate() {
        let (a, b) = (table.a[i], table.b[i]);
        assert_eq!(m0_msw(a, b), msw, "compartment {} M0 (msw)", i + 1);
        assert_eq!(m0_fsw(a, b), fsw, "compartment {} M0 (fsw)", i + 1);
        assert_eq!(b, computers.b[i], "compartment {} b", i + 1);
        assert_eq!(table.half_times[i], computers.half_times[i]);
        assert!(a >= computers.a[i], "B is never stricter than C");
    }
    assert_eq!(Variant::B.helium(), Variant::C.helium());
}

#[test]
fn zh_l16_helium_m_values_match_baker() {
    let table = he_table(Variant::C);
    for (i, &(msw, fsw, expected_slope)) in BAKER_ZHL16A_HE.iter().enumerate() {
        let (a, b) = (table.a[i], table.b[i]);
        assert_eq!(m0_msw(a, b), msw, "compartment {} M0 (msw)", i + 1);
        assert_eq!(m0_fsw(a, b), fsw, "compartment {} M0 (fsw)", i + 1);
        assert_eq!(slope(b), expected_slope, "compartment {} slope", i + 1);
    }
}

/// The same tables' row for compartment 1, the 1.51 minute helium
/// compartment that goes with the 4.0 minute nitrogen one: 41.0 msw,
/// 134.5 fsw, slope 2.3557. Variant A carries it; from compartment 2 down the
/// two helium tables are the same.
#[test]
fn zh_l16a_helium_compartment_one_matches_baker() {
    let table = he_table(Variant::A);
    assert_eq!(table.half_times[0], 1.51);
    let (a, b) = (table.a[0], table.b[0]);
    assert_eq!(m0_msw(a, b), 41.0);
    assert_eq!(m0_fsw(a, b), 134.5);
    assert_eq!(slope(b), 2.3557);

    let shared = he_table(Variant::C);
    assert_eq!(shared.half_times[0], 1.88);
    for i in 1..COMPARTMENTS {
        assert_eq!(table.half_times[i], shared.half_times[i]);
        assert_eq!((table.a[i], table.b[i]), (shared.a[i], shared.b[i]));
    }
    // The nitrogen side of the same pairing.
    assert_eq!(n2_table(Variant::A).half_times[0], 4.0);
    assert_eq!(n2_table(Variant::C).half_times[0], 5.0);
}

/// ZH-L16A surfacing M-values match Baker everywhere except compartment 4.
///
/// This crate's A set is the closed-form regression, which puts compartment
/// 4's `b` at 0.7725. Baker's ZH-L16A column, like the published B and C sets,
/// uses 0.7825 there: his single slope column reads 1.2780 = 1 / 0.7825, and
/// his M0 of 20.3 msw only comes out with that value. This test pins the
/// difference so that it stays a recorded decision rather than drifting either
/// way unnoticed.
///
/// The A slopes are not compared, because Baker prints one slope column shared
/// by A, B and C. It also carries a typo for compartment 1: 1.9082 for
/// 1 / 0.5050 = 1.9802, which his own M0 of 32.4 msw confirms.
#[test]
fn zh_l16a_nitrogen_m_values_match_baker_except_compartment_four() {
    let table = n2_table(Variant::A);
    for (i, &(msw, fsw)) in BAKER_ZHL16A_N2.iter().enumerate() {
        let (a, b) = (table.a[i], table.b[i]);
        if i == 3 {
            assert_eq!(b, 0.7725, "closed-form b for compartment 4");
            assert_eq!((m0_msw(a, b), m0_fsw(a, b)), (20.5, 67.3));
            assert_eq!((m0_msw(a, 0.7825), m0_fsw(a, 0.7825)), (msw, fsw));
            continue;
        }
        assert_eq!(m0_msw(a, b), msw, "compartment {} M0 (msw)", i + 1);
        assert_eq!(m0_fsw(a, b), fsw, "compartment {} M0 (fsw)", i + 1);
    }
}

/// Bühlmann's water vapour pressure, from the table in "Introductory Deco
/// Lessons": 0.0627 bar at a respiratory quotient of 1.0, quoted elsewhere in
/// the same lessons as 2.042 fsw.
#[test]
fn water_vapour_matches_baker() {
    approx(Bar::WATER_VAPOUR.to_f64(), 0.0627);
    close(Bar::WATER_VAPOUR.to_f64() / BAR_PER_FSW, 2.042, 5e-4);
}

/// The Schreiner example from "Introductory Deco Lessons".
///
/// Descend from the surface to 120 fsw at 60 fsw/min, two minutes, on trimix
/// 15/45, starting saturated with air at sea level. Baker works compartment 1:
/// the nitrogen tension starts at 24.46 fsw and arrives at 28.36 fsw.
///
/// His helium figure, 27.03 fsw, is for the 1.51 minute compartment 1, which
/// Variant A carries.
#[test]
fn schreiner_descent_matches_baker() {
    // Sea level at one atmosphere, depth measured in pressure.
    let env = Environment::new(bar(1.013_25), m(10.0)).unwrap();
    let depth_for = |fsw: f64| m(fsw * BAR_PER_FSW * 10.0);
    let mut model = DecoModel::new(env, Variant::A, GradientFactors::RAW);
    assert_eq!(n2_table(Variant::A).half_times[0], 4.0);

    let start = model.tissues().nitrogen()[0].to_f64() / BAR_PER_FSW;
    close(start, 24.46, 0.005);

    let trimix = mix(0.15, 0.45).unwrap();
    model
        .record_transit(Meters::ZERO, depth_for(120.0), mins(2.0), trimix)
        .unwrap();
    let arrived = model.tissues().nitrogen()[0].to_f64() / BAR_PER_FSW;
    close(arrived, 28.36, 0.005);

    assert_eq!(he_table(Variant::A).half_times[0], 1.51);
    // 27.035 here against his printed 27.03: within a hundredth of a foot of
    // sea water, though not within half of one. The 1.88 minute compartment
    // would arrive at about 23 fsw.
    let helium = model.tissues().helium()[0].to_f64() / BAR_PER_FSW;
    close(helium, 27.03, 0.01);
}

/// The 13/50 trimix dive Baker uses to illustrate gradient factors in
/// "Clearing Up The Confusion About Deep Stops": 90 msw, leaving the bottom at
/// 20 minutes.
fn bakers_trimix_dive(gf: GradientFactors) -> DecoModel {
    let env = Environment::new(bar(1.0), m(10.0)).unwrap();
    let trimix = mix(0.13, 0.50).unwrap();
    let mut model = DecoModel::new(env, Variant::C, gf);
    model
        .record_transit(Meters::ZERO, m(90.0), mins(3.0), trimix)
        .unwrap();
    model.record(m(90.0), mins(17.0), trimix).unwrap();
    model
}

/// Baker's coefficients for mixed inert gases, "Understanding M-values":
/// `a = (a_He * P_He + a_N2 * P_N2) / (P_He + P_N2)`, and the same for `b`.
#[test]
fn mixed_gas_coefficients_match_baker() {
    let model = bakers_trimix_dive(GradientFactors::RAW);
    let tissues = model.tissues();
    let (n2, he) = (n2_table(Variant::C), he_table(Variant::C));
    for i in 0..COMPARTMENTS {
        let (p_n2, p_he) = (tissues.nitrogen()[i].to_f64(), tissues.helium()[i].to_f64());
        let a = (he.a[i] * p_he + n2.a[i] * p_n2) / (p_he + p_n2);
        let b = (he.b[i] * p_he + n2.b[i] * p_n2) / (p_he + p_n2);
        close(
            tissues.blended_a(i, Variant::C).unwrap().to_f64(),
            a,
            FRACTION_STEP,
        );
        close(
            tissues.blended_b(i, Variant::C).unwrap().to_f64(),
            b,
            FRACTION_STEP,
        );
    }
}

/// Baker's tolerated ambient pressure under a gradient factor, "Clearing Up
/// The Confusion About Deep Stops":
/// `Pamb.tol = (Pt.i.g. - GF * a) / (GF / b - GF + 1)`.
///
/// With GF Low equal to GF High the factor is the same at every depth, so the
/// model's ceiling must be the deepest of these across compartments. The model
/// finds each compartment's ceiling by 30 steps of bisection between zero and
/// its tension, so agreement is to `tension / 2^30`.
#[test]
fn constant_gradient_factor_ceiling_matches_baker() {
    for gf in [0.2, 0.3, 0.5, 0.75, 0.85, 1.0] {
        let model = bakers_trimix_dive(factors(gf, gf));
        let tissues = model.tissues();
        let mut tolerated = f64::NEG_INFINITY;
        // The search closes on steps of 2^-27 bar, and rounds a few of them deeper.
        let resolution = 4.0 * 2f64.powi(-27);
        for i in 0..COMPARTMENTS {
            let a = tissues.blended_a(i, Variant::C).unwrap().to_f64();
            let b = tissues.blended_b(i, Variant::C).unwrap().to_f64();
            let tension = tissues.tension(i).map(Bar::to_f64).unwrap();
            tolerated = tolerated.max((tension - gf * a) / (gf / b - gf + 1.0));
        }
        close(model.ceiling_pressure().to_f64(), tolerated, resolution);
    }
}

/// Baker's M-value under a gradient factor, "Clearing Up The Confusion About
/// Deep Stops": `Pt.tol.i.g. = Pamb * (GF / b - GF + 1) + GF * a`. At GF = 1
/// it is the raw Bühlmann M-value.
#[test]
fn raw_m_value_matches_baker() {
    let model = bakers_trimix_dive(GradientFactors::RAW);
    let tissues = model.tissues();
    for ambient in [1.0, 2.2, 4.0, 7.3, 10.0] {
        for i in 0..COMPARTMENTS {
            let a = tissues.blended_a(i, Variant::C).unwrap().to_f64();
            let b = tissues.blended_b(i, Variant::C).unwrap().to_f64();
            let m = tissues
                .m_value(i, bar(ambient), Variant::C)
                .unwrap()
                .to_f64();
            let gf = 1.0;
            close(m, ambient * (gf / b - gf + 1.0) + gf * a, 1e-11);
        }
    }
}

/// Baker's gradient factor slope, "Clearing Up The Confusion About Deep Stops":
/// `GF slope = (GF Hi - GF Lo) / (0 - first stop depth)`, and at each stop
/// `GF = GF slope * current stop depth + GF Hi`. His example dive uses
/// GF 0.20/0.75 with a first stop at 54 msw.
#[test]
fn gradient_factor_slope_matches_baker() {
    let (low, high, first_stop) = (0.20, 0.75, 54.0);
    let gf = factors(low, high);
    let env = Environment::new(bar(1.0), m(10.0)).unwrap();
    let gf_slope = (high - low) / (0.0 - first_stop);
    let mut depth = first_stop;
    while depth >= 0.0 {
        let ours = gf.at(
            env.ambient_at(m(depth)),
            env.ambient_at(m(first_stop)),
            env.surface_pressure(),
        );
        close(ours.to_f64(), gf_slope * depth + high, FRACTION_STEP);
        depth -= 3.0;
    }
}
