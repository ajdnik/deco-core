import DecoSpec.Kinetics
import Mathlib.Topology.Order.OrderClosed

/-! Inert gas reaching the tissues from a rebreather loop.

With the controller holding its setpoint, the lungs hold water vapour, the
setpoint's worth of oxygen, and inert gas making up the rest. Near the surface
the setpoint cannot be reached and the loop is oxygen; past the depth where the
diluent alone delivers the setpoint it is plain diluent. These are properties
of that piecewise formula as a function of ambient pressure, for the total
inert pressure. They are not claims about any real loop. -/
namespace DecoSpec

/-- Total inert gas pressure in the lungs. `oxygen` is the diluent's oxygen
fraction. -/
noncomputable def loopInert (ambient vapour setpoint oxygen : ℝ) : ℝ :=
  if ambient ≤ setpoint + vapour then 0
  else if setpoint / oxygen + vapour ≤ ambient then (1 - oxygen) * (ambient - vapour)
  else ambient - vapour - setpoint

/-- Inside the band where the setpoint is held, the loop is an oxygen-free mix
breathed at the ambient pressure less the setpoint. -/
theorem loopInert_band (ambient vapour setpoint oxygen : ℝ)
    (hlow : setpoint + vapour < ambient) (hhigh : ambient < setpoint / oxygen + vapour) :
    loopInert ambient vapour setpoint oxygen = (ambient - setpoint) - vapour := by
  rw [loopInert, ite_eq_right (not_le.mpr hlow), ite_eq_right (not_le.mpr hhigh)]
  ring

/-- At the shallow cut the band formula has already fallen to zero. -/
theorem loopInert_oxygen_cut (vapour setpoint : ℝ) :
    (setpoint + vapour) - vapour - setpoint = 0 := by
  ring

/-- At the deep cut the band formula and the diluent formula agree. -/
theorem loopInert_diluent_cut (vapour setpoint oxygen : ℝ) (ho : oxygen ≠ 0) :
    (1 - oxygen) * ((setpoint / oxygen + vapour) - vapour) =
      (setpoint / oxygen + vapour) - vapour - setpoint := by
  field_simp
  ring

theorem loopInert_nonneg (ambient vapour setpoint oxygen : ℝ)
    (hs : 0 ≤ setpoint) (ho : oxygen ≤ 1) :
    0 ≤ loopInert ambient vapour setpoint oxygen := by
  unfold loopInert
  split_ifs with h1 h2
  · rfl
  · have : 0 ≤ ambient - vapour := by linarith [not_le.mp h1]
    exact mul_nonneg (by linarith) this
  · linarith [not_le.mp h1]

/-- Going deeper never lowers the inert gas pressure inspired. -/
theorem loopInert_monotone (a b vapour setpoint oxygen : ℝ)
    (hs : 0 ≤ setpoint) (ho0 : 0 < oxygen) (ho1 : oxygen ≤ 1) (hab : a ≤ b) :
    loopInert a vapour setpoint oxygen ≤ loopInert b vapour setpoint oxygen := by
  by_cases ha1 : a ≤ setpoint + vapour
  · have h0 : loopInert a vapour setpoint oxygen = 0 := by simp [loopInert, ha1]
    rw [h0]
    exact loopInert_nonneg b vapour setpoint oxygen hs ho1
  · have hb1 : ¬b ≤ setpoint + vapour := fun h => ha1 (hab.trans h)
    by_cases ha2 : setpoint / oxygen + vapour ≤ a
    · have hb2 : setpoint / oxygen + vapour ≤ b := ha2.trans hab
      simp only [loopInert, ite_eq_right ha1, ite_eq_right hb1, ite_eq_left ha2, ite_eq_left hb2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · by_cases hb2 : setpoint / oxygen + vapour ≤ b
      · simp only [loopInert, ite_eq_right ha1, ite_eq_right hb1, ite_eq_right ha2, ite_eq_left hb2]
        -- Short of the deep cut the diluent alone would not reach the setpoint.
        have h1 : oxygen * (a - vapour) < setpoint := by
          have hlt : a - vapour < setpoint / oxygen := by linarith [not_le.mp ha2]
          calc oxygen * (a - vapour) < oxygen * (setpoint / oxygen) :=
                mul_lt_mul_of_pos_left hlt ho0
            _ = setpoint := by field_simp
        have h2 : (1 - oxygen) * (a - vapour) ≤ (1 - oxygen) * (b - vapour) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith [h1, h2]
      · simp only [loopInert, ite_eq_right ha1, ite_eq_right hb1, ite_eq_right ha2, ite_eq_right hb2]
        linarith

/-- The two cuts join the pieces up: the inert pressure has no step at either
band edge, so it is continuous in ambient pressure. -/
theorem loopInert_continuous (vapour setpoint oxygen : ℝ)
    (hs : 0 ≤ setpoint) (ho0 : 0 < oxygen) (ho1 : oxygen ≤ 1) :
    Continuous fun a => loopInert a vapour setpoint oxygen := by
  unfold loopInert
  refine Continuous.if_le (f := fun a => a) (g := fun _ => setpoint + vapour)
    continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (f := fun _ => setpoint / oxygen + vapour) (g := fun a => a)
      (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
    intro a ha
    rw [← ha]
    exact loopInert_diluent_cut vapour setpoint oxygen (ne_of_gt ho0)
  · intro a ha
    subst ha
    split_ifs with h
    · -- The diluent alone reaches the setpoint at the shallow cut only when the
      -- setpoint is zero or the diluent is pure oxygen; either way no inert gas.
      have hdiv : setpoint ≤ setpoint * oxygen := by
        rwa [add_le_add_iff_right, div_le_iff₀ ho0] at h
      have heq : setpoint * oxygen = setpoint :=
        le_antisymm (mul_le_of_le_one_right hs ho1) hdiv
      linear_combination heq
    · exact (loopInert_oxygen_cut vapour setpoint).symm

/-- A depth change inside the band is a linear ramp of inspired inert gas, so
Schreiner's solution for that ramp solves the loop's tissue equation exactly. -/
theorem loop_transit_ode (initial a rate vapour setpoint oxygen k t : ℝ) (hk : k ≠ 0)
    (hlow : setpoint + vapour < a + rate * t)
    (hhigh : a + rate * t < setpoint / oxygen + vapour) :
    HasDerivAt (schreiner initial (a - setpoint - vapour) rate k)
      (k * (loopInert (a + rate * t) vapour setpoint oxygen -
        schreiner initial (a - setpoint - vapour) rate k t)) t := by
  have h := schreiner_ode initial (a - setpoint - vapour) rate k t hk
  rw [loopInert_band _ _ _ _ hlow hhigh]
  convert h using 2
  ring

end DecoSpec
