//! The model a dive computer or planner drives.

use crate::environment::{atmospheric_pressure, Environment};
use crate::gas::Gas;
use crate::gradient::GradientFactors;
use crate::oxygen::OxygenExposure;
use crate::tables::{Variant, COMPARTMENTS};
use crate::tissue::Tissues;
use crate::units::{Bar, Meters, Minutes};

/// Iterations of the ceiling bisection.
///
/// The gradient factor ceiling has a closed form (the allowed tension is
/// quadratic in pressure once the sliding factor is substituted in), but the
/// bisection is short, obviously correct, and cannot produce a complex root or
/// pick the wrong branch. Thirty halvings of a 0..4 bar bracket land inside a
/// nanobar, far below anything the model means. At 16 compartments this is
/// under a thousand floating point operations per query, which is nothing even
/// on a microcontroller sampling once a second.
const CEILING_ITERATIONS: u32 = 30;

/// Longest bottom time the no-decompression search will consider.
const NDL_SEARCH_CEILING_MINUTES: f64 = 360.0;

/// A diver, their tissue loading, their oxygen exposure, and the settings the
/// model is running under.
///
/// # Persisting across a power cycle
///
/// [`DecoModel::tissues`] and [`DecoModel::oxygen`] are plain `Copy` data.
/// Save them, and rebuild with [`DecoModel::from_parts`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DecoModel {
    tissues: Tissues,
    oxygen: OxygenExposure,
    environment: Environment,
    variant: Variant,
    gradient_factors: GradientFactors,
    /// Deepest stop pressure seen this ascent, the reference GF Low is pinned
    /// to. `None` until a decompression obligation appears.
    gradient_reference: Option<Bar>,
}

impl DecoModel {
    /// A diver at the surface, equilibrated on air.
    pub fn new(
        environment: Environment,
        variant: Variant,
        gradient_factors: GradientFactors,
    ) -> Self {
        DecoModel {
            tissues: Tissues::equilibrated(environment.surface_pressure(), Gas::AIR),
            oxygen: OxygenExposure::new(),
            environment,
            variant,
            gradient_factors,
            gradient_reference: None,
        }
    }

    /// Rebuild from saved state.
    pub fn from_parts(
        tissues: Tissues,
        oxygen: OxygenExposure,
        environment: Environment,
        variant: Variant,
        gradient_factors: GradientFactors,
    ) -> Self {
        DecoModel {
            tissues,
            oxygen,
            environment,
            variant,
            gradient_factors,
            gradient_reference: None,
        }
    }

    /// Current tissue loading.
    #[inline]
    pub const fn tissues(&self) -> &Tissues {
        &self.tissues
    }

    /// Current oxygen exposure.
    #[inline]
    pub const fn oxygen(&self) -> &OxygenExposure {
        &self.oxygen
    }

    /// The dive site.
    #[inline]
    pub const fn environment(&self) -> &Environment {
        &self.environment
    }

    /// Which coefficient set is in use.
    #[inline]
    pub const fn variant(&self) -> Variant {
        self.variant
    }

    /// The gradient factors in use.
    #[inline]
    pub const fn gradient_factors(&self) -> GradientFactors {
        self.gradient_factors
    }

    /// Change gradient factors mid-dive. The deep reference is left alone.
    #[inline]
    pub fn set_gradient_factors(&mut self, gf: GradientFactors) {
        self.gradient_factors = gf;
    }

    /// Forget the deep gradient reference.
    ///
    /// Call this between dives. The reference is the deepest stop of *this*
    /// ascent, and carrying it into the next dive would bias every gradient
    /// factor on that dive toward GF Low.
    #[inline]
    pub fn reset_gradient_reference(&mut self) {
        self.gradient_reference = None;
    }

    /// Spend `duration` at a fixed depth breathing `gas`.
    ///
    /// This is the call a dive computer makes every sample tick.
    pub fn record(&mut self, depth: Meters, duration: Minutes, gas: Gas) {
        let ambient = self.environment.ambient_at(depth);
        self.tissues
            .constant_depth(ambient, gas, duration, self.variant);
        self.oxygen.accumulate(gas.ppo2(ambient), duration);
        self.refresh_gradient_reference();
    }

    /// Move between two depths at a constant rate, breathing `gas`.
    ///
    /// Uses the Schreiner equation, so the travel leg is charged at the
    /// pressure the diver was actually at throughout rather than at either
    /// endpoint. Planners want this; a real-time computer sampling every second
    /// can get away with [`DecoModel::record`].
    pub fn record_transit(&mut self, from: Meters, to: Meters, duration: Minutes, gas: Gas) {
        let from_p = self.environment.ambient_at(from);
        let to_p = self.environment.ambient_at(to);
        self.tissues
            .transit(from_p, to_p, gas, duration, self.variant);
        // Charge oxygen at the mean pressure across the leg.
        let mean = Bar::new((from_p.get() + to_p.get()) / 2.0);
        self.oxygen.accumulate(gas.ppo2(mean), duration);
        self.refresh_gradient_reference();
    }

    /// A surface interval, breathing air.
    #[inline]
    pub fn surface_interval(&mut self, duration: Minutes) {
        self.record(Meters::ZERO, duration, Gas::AIR);
        self.oxygen.decay_cns(duration);
        self.reset_gradient_reference();
    }

    /// The raw Bühlmann ceiling, ignoring gradient factors entirely.
    pub fn raw_ceiling(&self) -> Meters {
        self.environment
            .depth_at(self.tissues.controlling_pressure(self.variant))
            .non_negative()
    }

    /// The ceiling the diver must respect, with gradient factors applied.
    ///
    /// The shallowest depth any compartment permits right now. Zero means the
    /// diver may surface directly.
    pub fn ceiling(&self) -> Meters {
        self.environment
            .depth_at(self.ceiling_pressure())
            .non_negative()
    }

    /// The ceiling as an absolute pressure, with gradient factors applied.
    ///
    /// Unlike [`DecoModel::ceiling`] this is not clamped at the surface, so it
    /// can answer questions about going *above* sea level.
    pub fn ceiling_pressure(&self) -> Bar {
        let reference = self.effective_reference();
        let mut worst = f64::NEG_INFINITY;
        for i in 0..COMPARTMENTS {
            let p = self.compartment_ceiling(i, reference).get();
            if p > worst {
                worst = p;
            }
        }
        Bar::new(worst)
    }

    /// Whether the diver currently owes decompression.
    #[inline]
    pub fn in_decompression(&self) -> bool {
        self.ceiling_pressure().get() > self.environment.surface_pressure().get()
    }

    /// How much longer the diver may stay at `depth` on `gas` before owing a
    /// decompression stop.
    ///
    /// `None` means they already owe one. Times are searched up to six hours;
    /// a profile with no limit inside that window returns six hours.
    pub fn no_decompression_limit(&self, depth: Meters, gas: Gas) -> Option<Minutes> {
        if self.in_decompression() {
            return None;
        }

        let owes_after = |minutes: f64| -> bool {
            let mut probe = *self;
            probe.record(depth, Minutes::new(minutes), gas);
            probe.in_decompression()
        };

        if !owes_after(NDL_SEARCH_CEILING_MINUTES) {
            return Some(Minutes::new(NDL_SEARCH_CEILING_MINUTES));
        }

        // Ceiling grows monotonically with bottom time at a fixed depth, so a
        // plain bisection finds the crossing.
        let (mut lo, mut hi) = (0.0, NDL_SEARCH_CEILING_MINUTES);
        for _ in 0..CEILING_ITERATIONS {
            let mid = (lo + hi) / 2.0;
            if owes_after(mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        Some(Minutes::new(lo))
    }

    /// Whether the diver may ascend to `altitude` without exceeding their
    /// ceiling. Flying after diving, or driving over a mountain pass.
    ///
    /// This answers what the *model* permits. It is not the same question as
    /// what is wise: agency guidance on flying after diving comes from chamber
    /// trials rather than from any dissolved gas model, and recommends waiting
    /// far longer than this will report. Do not use it to clear a flight.
    pub fn permits_altitude(&self, altitude: Meters) -> bool {
        atmospheric_pressure(altitude).get() >= self.ceiling_pressure().get()
    }

    /// The gradient factor currently in force at `pressure`.
    pub fn gradient_factor_at(&self, pressure: Bar) -> f64 {
        self.gradient_factors.at(
            pressure,
            self.effective_reference(),
            self.environment.surface_pressure(),
        )
    }

    /// Reference pressure GF Low is pinned to, falling back to the surface when
    /// no obligation has appeared yet.
    #[inline]
    fn effective_reference(&self) -> Bar {
        self.gradient_reference
            .unwrap_or(self.environment.surface_pressure())
    }

    /// The most inert gas a compartment may hold at `pressure`, after gradient
    /// factors.
    fn allowed_tension(&self, i: usize, pressure: Bar, reference: Bar) -> f64 {
        let gf = self.gradient_factors.at(
            pressure,
            reference,
            self.environment.surface_pressure(),
        );
        let m = self.tissues.m_value(i, pressure, self.variant).get();
        pressure.get() + gf * (m - pressure.get())
    }

    /// Lowest pressure at which one compartment is within its allowance.
    fn compartment_ceiling(&self, i: usize, reference: Bar) -> Bar {
        let tension = self.tissues.tension(i);
        // A compartment never needs more pressure than the gas it is holding.
        let (mut lo, mut hi) = (0.0_f64, tension);
        for _ in 0..CEILING_ITERATIONS {
            let mid = (lo + hi) / 2.0;
            if self.allowed_tension(i, Bar::new(mid), reference) < tension {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        Bar::new(hi)
    }

    /// Deepen the gradient reference if the current loading calls for it.
    ///
    /// GF Low is defined against the first stop of the ascent, so the reference
    /// is the deepest stop the loading has ever demanded. It only ever moves
    /// deeper within one dive, and [`DecoModel::reset_gradient_reference`]
    /// clears it between dives.
    fn refresh_gradient_reference(&mut self) {
        let gf_low = self.gradient_factors.low();
        let surface = self.environment.surface_pressure().get();
        let mut deepest = surface;

        for i in 0..COMPARTMENTS {
            let a = self.tissues.blended_a(i, self.variant);
            let b = self.tissues.blended_b(i, self.variant);
            if b <= 0.0 {
                continue;
            }
            // Solving M_gf(P) = tension for P with a fixed GF Low, which is
            // linear and so has a closed form.
            let denominator = 1.0 - gf_low + gf_low / b;
            if denominator.abs() < f64::EPSILON {
                continue;
            }
            let p = (self.tissues.tension(i) - gf_low * a) / denominator;
            if p > deepest {
                deepest = p;
            }
        }

        if deepest > surface {
            let deeper_than_existing = match self.gradient_reference {
                Some(existing) => deepest > existing.get(),
                None => true,
            };
            if deeper_than_existing {
                self.gradient_reference = Some(Bar::new(deepest));
            }
        }
    }
}
