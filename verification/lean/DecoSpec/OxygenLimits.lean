import DecoSpec.Oxygen

/-! The limit the CNS clock runs against past the end of the NOAA table.

The table stops at 1.6 bar with a 45 minute limit, the entry before it being
120 minutes at 1.5 bar. The clock continues that last segment as a straight
line in the logarithm of the limit, and never takes the limit below one second.
These are properties of that formula and say nothing about oxygen tolerance.
`FixedOxygenClock` bounds the error of the integer code that evaluates it. -/
namespace DecoSpec

/-- The last table segment continued: each further 0.1 bar multiplies the
limit by 45/120. -/
noncomputable def cnsContinuation (pressure : ℝ) : ℝ :=
  45 * (45 / 120 : ℝ) ^ ((pressure - 8 / 5) / (1 / 10))

/-- The clock's limit: the table's own value up to 1.6 bar, and past it the
continuation, floored at one second. -/
noncomputable def cnsClockLimit (table pressure : ℝ) : ℝ :=
  if pressure ≤ 8 / 5 then table else max (1 / 60) (cnsContinuation pressure)

theorem cnsContinuation_table_end : cnsContinuation (8 / 5) = 45 := by
  simp [cnsContinuation]

theorem cnsContinuation_previous_node : cnsContinuation (3 / 2) = 120 := by
  have h : ((3 / 2 : ℝ) - 8 / 5) / (1 / 10) = -1 := by norm_num
  rw [cnsContinuation, h, Real.rpow_neg_one]
  norm_num

theorem cnsContinuation_positive (pressure : ℝ) : 0 < cnsContinuation pressure := by
  unfold cnsContinuation
  have : (0 : ℝ) < (45 / 120 : ℝ) ^ ((pressure - 8 / 5) / (1 / 10)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  positivity

theorem cnsContinuation_step (pressure : ℝ) :
    cnsContinuation (pressure + 1 / 10) = 45 / 120 * cnsContinuation pressure := by
  have h : (pressure + 1 / 10 - 8 / 5) / (1 / 10) = (pressure - 8 / 5) / (1 / 10) + 1 := by
    ring
  rw [cnsContinuation, h, Real.rpow_add (by norm_num), Real.rpow_one, cnsContinuation]
  ring

theorem cnsContinuation_antitone (p q : ℝ) (h : p ≤ q) :
    cnsContinuation q ≤ cnsContinuation p := by
  unfold cnsContinuation
  have hexp : (p - 8 / 5) / (1 / 10) ≤ (q - 8 / 5) / (1 / 10) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have := Real.rpow_le_rpow_of_exponent_ge (x := (45 / 120 : ℝ)) (by norm_num) (by norm_num) hexp
  linarith

theorem cnsClockLimit_within_table (table pressure : ℝ) (h : pressure ≤ 8 / 5) :
    cnsClockLimit table pressure = table := by
  simp [cnsClockLimit, h]

theorem cnsClockLimit_positive (table pressure : ℝ) (ht : 0 < table) :
    0 < cnsClockLimit table pressure := by
  unfold cnsClockLimit
  split_ifs
  · exact ht
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem cnsClockLimit_past_table (table pressure : ℝ) (h : 8 / 5 < pressure) :
    1 / 60 ≤ cnsClockLimit table pressure ∧ cnsClockLimit table pressure ≤ 45 := by
  have hc : cnsContinuation pressure ≤ 45 := by
    have := cnsContinuation_antitone (8 / 5) pressure h.le
    rwa [cnsContinuation_table_end] at this
  rw [cnsClockLimit, ite_eq_right (not_le.mpr h)]
  exact ⟨le_max_left _ _, max_le (by norm_num) hc⟩

theorem cnsClockLimit_antitone_past_table (table p q : ℝ) (hp : 8 / 5 < p) (hpq : p ≤ q) :
    cnsClockLimit table q ≤ cnsClockLimit table p := by
  rw [cnsClockLimit, cnsClockLimit, ite_eq_right (not_le.mpr hp),
    ite_eq_right (not_le.mpr (lt_of_lt_of_le hp hpq))]
  exact max_le_max le_rfl (cnsContinuation_antitone p q hpq)

/-- Charging against the clock's limit never lowers the clock. -/
theorem cnsClock_charge_nondecreasing (current pressure duration table : ℝ)
    (ht : 0 ≤ duration) (hl : 0 < table) :
    current ≤ cnsCharge current pressure duration (cnsClockLimit table pressure) :=
  cnsCharge_nondecreasing current pressure duration _ ht
    (cnsClockLimit_positive table pressure hl)

end DecoSpec
