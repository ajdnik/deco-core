import DecoSpec.FixedExp
import DecoSpec.FixedPressure
import DecoSpec.FixedOxygen
import DecoSpec.OxygenLimits

/-! The oxygen exposure limits in fixed point: `interpolate`, `cns_limit_minutes`,
`cns_daily_limit_minutes` and `cns_clock_limit_minutes` in `src/oxygen.rs`.

A table is a list of entries in millibar and minutes. The code stores each
pressure to the nearest `2^-40` bar and interpolates in milliseconds; past the
CNS table it continues the last segment through `exp2`. Every limit is within a
millisecond of the real one, even when the pressure is itself `2^-38` bar off. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-! ### The tables -/

/-- `CNS_LIMITS`: millibar and minutes. -/
def cnsNodes : List (ℕ × ℕ) :=
  [(600, 720), (700, 570), (800, 450), (900, 360), (1000, 300), (1100, 240), (1200, 210),
    (1300, 180), (1400, 150), (1500, 120), (1600, 45)]

/-- `DAILY_LIMITS`. -/
def dailyNodes : List (ℕ × ℕ) :=
  [(600, 720), (700, 570), (800, 450), (900, 360), (1000, 300), (1100, 270), (1200, 240),
    (1300, 210), (1400, 180), (1500, 180), (1600, 150)]

/-- `Bar::from_millibar`. -/
def millibarFx (mb : ℕ) : ℤ := ((mb * 2 ^ 40 + 500) / 1000 : ℕ)

/-- `interpolate` past its first entry `a`, in milliseconds. -/
def tableFx (a : ℕ × ℕ) : List (ℕ × ℕ) → ℤ → ℤ
  | [], _ => 60000 * a.2
  | b :: rest, p =>
    if p ≤ millibarFx b.1 then
      cnsInterpFx (millibarFx a.1) (60000 * a.2) (millibarFx b.1) (60000 * b.2) p
    else tableFx b rest p

/-- `interpolate`, for a pressure of at least half a bar. -/
def limitFx : List (ℕ × ℕ) → ℤ → ℤ
  | [], _ => 0
  | a :: rest, p => if p ≤ millibarFx a.1 then 60000 * a.2 else tableFx a rest p

/-- The straight line through two entries, in minutes at a pressure in bar. -/
noncomputable def nodeLine (a b : ℕ × ℕ) (x : ℝ) : ℝ :=
  a.2 + ((b.2 : ℝ) - a.2) * ((x - a.1 / 1000) / ((b.1 : ℝ) / 1000 - a.1 / 1000))

/-- The real table past its first entry: straight lines between entries, and the
last entry past the end. -/
noncomputable def realTable (a : ℕ × ℕ) : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => a.2
  | b :: rest, x => if x ≤ b.1 / 1000 then nodeLine a b x else realTable b rest x

/-- The real table: its first entry holds below it. -/
noncomputable def realLimit : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | a :: rest, x => if x ≤ a.1 / 1000 then a.2 else realTable a rest x

/-- What both tables satisfy: entries 100 millibar apart, each limit at most the one
before it and at most 150 minutes less, none over 720. -/
def TableOK (a : ℕ × ℕ) : List (ℕ × ℕ) → Prop
  | [] => a.2 ≤ 720
  | b :: rest => a.2 ≤ 720 ∧ b.1 = a.1 + 100 ∧ b.2 ≤ a.2 ∧ a.2 ≤ b.2 + 150 ∧ TableOK b rest

theorem cnsNodes_ok : TableOK (600, 720) cnsNodes.tail := by simp [cnsNodes, TableOK]

theorem dailyNodes_ok : TableOK (600, 720) dailyNodes.tail := by simp [dailyNodes, TableOK]

theorem millibarFx_error (mb : ℕ) :
    |(millibarFx mb : ℝ) - mb / 1000 * 2 ^ 40| ≤ 1 / 2 := by
  have h1 : 1000 * ((mb * 2 ^ 40 + 500) / 1000) ≤ mb * 2 ^ 40 + 500 := by omega
  have h2 : mb * 2 ^ 40 ≤ 1000 * ((mb * 2 ^ 40 + 500) / 1000) + 500 := by omega
  unfold millibarFx
  generalize (mb * 2 ^ 40 + 500) / 1000 = q at h1 h2 ⊢
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  have h2' := (Nat.cast_le (α := ℝ)).mpr h2
  cast_powers at h1' h2'
  rw [Int.cast_natCast, abs_le]; constructor <;> linarith

/-- A segment changes by at most 1500 minutes a bar. -/
theorem nodeLine_slope (a b : ℕ × ℕ) (hw : b.1 = a.1 + 100) (h1 : b.2 ≤ a.2)
    (h2 : a.2 ≤ b.2 + 150) :
    (∀ x, |nodeLine a b x - a.2| ≤ 1500 * |x - a.1 / 1000|) ∧
      ∀ x, |nodeLine a b x - b.2| ≤ 1500 * |x - b.1 / 1000| := by
  have hwR : (b.1 : ℝ) = a.1 + 100 := by exact_mod_cast hw
  have h1R : (b.2 : ℝ) ≤ a.2 := by exact_mod_cast h1
  have h2R : (a.2 : ℝ) ≤ b.2 + 150 := by exact_mod_cast h2
  have hd : |((b.2 : ℝ) - a.2) * 10| ≤ 1500 := by rw [abs_le]; constructor <;> linarith
  unfold nodeLine
  rw [hwR]
  constructor <;> intro x
  · rw [show (a.2 : ℝ) + ((b.2 : ℝ) - a.2) * ((x - a.1 / 1000) / (((a.1 : ℝ) + 100) / 1000 -
      a.1 / 1000)) - a.2 = ((b.2 : ℝ) - a.2) * 10 * (x - a.1 / 1000) by field_simp; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  · rw [show (a.2 : ℝ) + ((b.2 : ℝ) - a.2) * ((x - a.1 / 1000) / (((a.1 : ℝ) + 100) / 1000 -
      a.1 / 1000)) - b.2 = ((b.2 : ℝ) - a.2) * 10 * (x - ((a.1 : ℝ) + 100) / 1000) by
        field_simp; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

/-- So does the table from any entry on. -/
theorem realTable_near : ∀ (rest : List (ℕ × ℕ)) (a : ℕ × ℕ) (x : ℝ), TableOK a rest →
    |realTable a rest x - a.2| ≤ 1500 * |x - a.1 / 1000| := by
  intro rest
  induction rest with
  | nil => intro a x _; simp only [realTable, sub_self, abs_zero]; positivity
  | cons b rest ih =>
    intro a x h
    obtain ⟨-, hw, h1, h2, hr⟩ := h
    have hwR : (b.1 : ℝ) = a.1 + 100 := by exact_mod_cast hw
    have hs := nodeLine_slope a b hw h1 h2
    unfold realTable
    split_ifs with hx
    · exact hs.1 x
    · push Not at hx
      have h3 := ih b x hr
      have h4 := hs.1 (b.1 / 1000)
      have h5 : nodeLine a b (b.1 / 1000) = b.2 := by
        have := hs.2 (b.1 / 1000)
        rw [sub_self, abs_zero, mul_zero] at this
        linarith [abs_nonpos_iff.mp this]
      rw [h5] at h4
      have e1 : |x - (b.1 : ℝ) / 1000| = x - b.1 / 1000 := abs_of_pos (by linarith)
      have e2 : |(b.1 : ℝ) / 1000 - a.1 / 1000| = b.1 / 1000 - a.1 / 1000 :=
        abs_of_nonneg (by linarith)
      have e3 : |x - (a.1 : ℝ) / 1000| = x - a.1 / 1000 := abs_of_nonneg (by linarith)
      rw [e1] at h3; rw [e2] at h4; rw [e3]
      have := abs_sub_le (realTable b rest x) b.2 a.2
      linarith

/-! ### The computed tables -/

/-- One segment: half a millisecond of rounding, and a hundredth from the share. -/
theorem segment_error (a b : ℕ × ℕ) (p : ℤ) (x : ℝ) (hw : b.1 = a.1 + 100) (h1 : b.2 ≤ a.2)
    (h2 : a.2 ≤ b.2 + 150) (hpa : millibarFx a.1 ≤ p) (hpb : p ≤ millibarFx b.1)
    (hpx : |(p : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38) :
    |(cnsInterpFx (millibarFx a.1) (60000 * a.2) (millibarFx b.1) (60000 * b.2) p : ℝ) -
      60000 * nodeLine a b x| ≤ 51 / 100 := by
  have ha := abs_le.mp (millibarFx_error a.1)
  have hb := abs_le.mp (millibarFx_error b.1)
  have hwR : (b.1 : ℝ) = a.1 + 100 := by exact_mod_cast hw
  have h1R : (b.2 : ℝ) ≤ a.2 := by exact_mod_cast h1
  have h2R : (a.2 : ℝ) ≤ b.2 + 150 := by exact_mod_cast h2
  have hpaR : (millibarFx a.1 : ℝ) ≤ p := by exact_mod_cast hpa
  have hpbR : (p : ℝ) ≤ millibarFx b.1 := by exact_mod_cast hpb
  unfold cnsInterpFx nodeLine
  set A := millibarFx a.1
  set B := millibarFx b.1
  have hpx' : |(p : ℝ) - x * 2 ^ 40| ≤ 4 := by
    have h : |((p : ℝ) / 2 ^ 40 - x) * 2 ^ 40| ≤ 1 / 2 ^ 38 * 2 ^ 40 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
      exact mul_le_mul_of_nonneg_right hpx (by positivity)
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)] at h
    exact h.trans (by norm_num)
  have hpx'' := abs_le.mp hpx'
  rw [hwR] at hb ⊢
  -- The share of the segment, in steps and in bar.
  have hW : |((B : ℝ) - A) - 2 ^ 40 / 10| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hW' := abs_le.mp hW
  have hWpos : (2 : ℝ) ^ 36 ≤ (B : ℝ) - A := by
    have : (2 : ℝ) ^ 36 ≤ 2 ^ 40 / 10 - 1 := by norm_num
    linarith
  have hWpos' : (0 : ℝ) < (B : ℝ) - A := lt_of_lt_of_le (by positivity) hWpos
  have hBA : 0 < (B - A).natAbs := by
    have : (0 : ℝ) < ((B - A : ℤ) : ℝ) := by push_cast; exact hWpos'
    have : 0 < B - A := by exact_mod_cast this
    omega
  have hsh := shareFx_error (p - A).natAbs (B - A).natAbs hBA (by omega)
  have n1 : (((p - A).natAbs : ℕ) : ℝ) = (p : ℝ) - A := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
  have n2 : (((B - A).natAbs : ℕ) : ℝ) = (B : ℝ) - A := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
  rw [n1, n2] at hsh
  have hsc := scaleFx_error (60000 * (b.2 : ℤ) - 60000 * (a.2 : ℤ))
    (shareFx (p - A).natAbs (B - A).natAbs)
  set s := (shareFx (p - A).natAbs (B - A).natAbs : ℝ) / 2 ^ 64
  set S := (scaleFx (60000 * (b.2 : ℤ) - 60000 * (a.2 : ℤ))
    (shareFx (p - A).natAbs (B - A).natAbs) : ℝ)
  push_cast at hsc ⊢
  have hx1 : |x - a.1 / 1000| ≤ 11 / 100 := by
    rw [abs_le]
    constructor
    · have : -(5 : ℝ) ≤ (x - a.1 / 1000) * 2 ^ 40 := by linarith [hpx''.2, ha.1]
      have h3 : (5 : ℝ) ≤ 11 / 100 * 2 ^ 40 := by norm_num
      nlinarith
    · have : (x - a.1 / 1000) * 2 ^ 40 ≤ 2 ^ 40 / 10 + 6 := by linarith [hpx''.1, hW'.2, ha.2]
      have h3 : (2 : ℝ) ^ 40 / 10 + 6 ≤ 11 / 100 * 2 ^ 40 := by norm_num
      nlinarith
  have hq : |((p : ℝ) - A) / (B - A) - (x - a.1 / 1000) * 10| ≤ 1 / 2 ^ 33 := by
    rw [div_sub' hWpos'.ne', abs_div, abs_of_pos hWpos', div_le_iff₀ hWpos']
    have h3 : |(10 * (x - a.1 / 1000)) * ((B : ℝ) - A - 2 ^ 40 / 10)| ≤ 11 / 10 * 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      exact mul_le_mul (by linarith) hW (abs_nonneg _) (by norm_num)
    have h4 : |((p : ℝ) - x * 2 ^ 40) - (A - a.1 / 1000 * 2 ^ 40)| ≤ 4 + 1 / 2 :=
      (abs_sub _ _).trans (add_le_add hpx' (millibarFx_error a.1))
    rw [show (p : ℝ) - A - (B - A) * ((x - a.1 / 1000) * 10) =
      (((p : ℝ) - x * 2 ^ 40) - (A - a.1 / 1000 * 2 ^ 40)) -
        (10 * (x - a.1 / 1000)) * ((B : ℝ) - A - 2 ^ 40 / 10) by ring]
    refine ((abs_sub _ _).trans (add_le_add h4 h3)).trans ?_
    have : (1 : ℝ) / 2 ^ 33 * 2 ^ 36 ≤ 1 / 2 ^ 33 * ((B : ℝ) - A) :=
      mul_le_mul_of_nonneg_left hWpos (by positivity)
    refine le_trans ?_ this
    norm_num
  have hs : |s - (x - a.1 / 1000) * 10| ≤ 1 / 2 ^ 30 + 1 / 2 ^ 33 :=
    (abs_sub_le _ _ _).trans (add_le_add hsh hq)
  have hd : |(60000 * (b.2 : ℝ) - 60000 * a.2)| ≤ 9000000 := by
    rw [abs_le]; constructor <;> linarith
  have hm : |(60000 * (b.2 : ℝ) - 60000 * a.2) * (s - (x - a.1 / 1000) * 10)| ≤
      9000000 * (1 / 2 ^ 30 + 1 / 2 ^ 33) := by
    rw [abs_mul]; exact mul_le_mul hd hs (abs_nonneg _) (by norm_num)
  rw [show 60000 * (a.2 : ℝ) + S - 60000 * (a.2 + ((b.2 : ℝ) - a.2) * ((x - a.1 / 1000) /
      (((a.1 : ℝ) + 100) / 1000 - a.1 / 1000))) =
    (S - (60000 * (b.2 : ℝ) - 60000 * a.2) * s) +
      (60000 * (b.2 : ℝ) - 60000 * a.2) * (s - (x - a.1 / 1000) * 10) by field_simp; ring]
  refine ((abs_add_le _ _).trans (add_le_add hsc hm)).trans ?_
  norm_num

/-- Past an entry both tables stay close to it for as long as the pressure does. -/
theorem near_entry (rest : List (ℕ × ℕ)) (a : ℕ × ℕ) (x : ℝ) (h : TableOK a rest)
    (hx : |x - a.1 / 1000| ≤ 1 / 2 ^ 37) : |realTable a rest x - a.2| ≤ 1 / 2 ^ 26 :=
  (realTable_near rest a x h).trans
    ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (by norm_num))

/-- A stored pressure and a real one on different sides of an entry are both next
to it. -/
theorem straddle (mb : ℕ) (p : ℤ) (x : ℝ) (hpx : |(p : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38)
    (h : (p ≤ millibarFx mb ∧ (mb : ℝ) / 1000 < x) ∨ (millibarFx mb < p ∧ x ≤ (mb : ℝ) / 1000)) :
    |x - mb / 1000| ≤ 1 / 2 ^ 37 := by
  have hm : |((millibarFx mb : ℝ) - mb / 1000 * 2 ^ 40) / 2 ^ 40| ≤ 1 / 2 / 2 ^ 40 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    exact div_le_div_of_nonneg_right (millibarFx_error mb) (by positivity)
  rw [sub_div, mul_div_cancel_right₀ _ (by positivity)] at hm
  have hm := abs_le.mp hm
  have hp := abs_le.mp hpx
  have hc : (1 : ℝ) / 2 / 2 ^ 40 + 1 / 2 ^ 38 ≤ 1 / 2 ^ 37 := by norm_num
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (p : ℝ) / 2 ^ 40 ≤ millibarFx mb / 2 ^ 40 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2, hp.1, hp.2]
  · have h1' : (millibarFx mb : ℝ) / 2 ^ 40 ≤ p / 2 ^ 40 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1.le) (by positivity)
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2, hp.1, hp.2]

theorem tableFx_error : ∀ (rest : List (ℕ × ℕ)) (a : ℕ × ℕ) (p : ℤ) (x : ℝ), TableOK a rest →
    millibarFx a.1 ≤ p → |(p : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38 →
    |(tableFx a rest p : ℝ) - 60000 * realTable a rest x| ≤ 51 / 100 + rest.length / 500 := by
  intro rest
  induction rest with
  | nil => intro a p x _ _ _; simp only [tableFx, realTable]; push_cast; simp; norm_num
  | cons b rest ih =>
    intro a p x h hpa hpx
    have hok := h
    obtain ⟨-, hw, h1, h2, hr⟩ := h
    have hs := (nodeLine_slope a b hw h1 h2).2 x
    have hlen : (((b :: rest).length : ℕ) : ℝ) / 500 = rest.length / 500 + 1 / 500 := by
      rw [List.length_cons]; push_cast; ring
    have hlen0 : (0 : ℝ) ≤ (rest.length : ℝ) / 500 := by positivity
    rw [hlen]
    -- The two formulas at an entry they straddle.
    have hcross : |x - b.1 / 1000| ≤ 1 / 2 ^ 37 →
        |60000 * nodeLine a b x - 60000 * realTable b rest x| ≤ 1 / 500 := by
      intro hx
      have g1 := near_entry rest b x hr hx
      have g2 : |nodeLine a b x - b.2| ≤ 1 / 2 ^ 26 := hs.trans
        ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (by norm_num))
      rw [abs_le] at g1 g2 ⊢
      constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]
    unfold tableFx realTable
    split_ifs with hp hx hx
    · exact (segment_error a b p x hw h1 h2 hpa hp hpx).trans (by linarith)
    · have g := hcross (straddle b.1 p x hpx (Or.inl ⟨hp, not_le.mp hx⟩))
      refine (abs_sub_le _ (60000 * nodeLine a b x) _).trans ((add_le_add
        (segment_error a b p x hw h1 h2 hpa hp hpx) g).trans (by linarith))
    · have g := hcross (straddle b.1 p x hpx (Or.inr ⟨not_le.mp hp, hx⟩))
      rw [abs_sub_comm] at g
      refine (abs_sub_le _ (60000 * realTable b rest x) _).trans ((add_le_add
        (ih b p x hr (not_le.mp hp).le hpx) g).trans (by linarith))
    · exact (ih b p x hr (not_le.mp hp).le hpx).trans (by linarith)

/-- `interpolate` on a table of eleven entries is within 0.6 milliseconds of the
real table, at a real pressure within `2^-38` bar of the stored one. -/
theorem limitFx_error (a : ℕ × ℕ) (rest : List (ℕ × ℕ)) (h : TableOK a rest)
    (hlen : rest.length ≤ 10) (p : ℤ) (x : ℝ) (hpx : |(p : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38) :
    |(limitFx (a :: rest) p : ℝ) - 60000 * realLimit (a :: rest) x| ≤ 3 / 5 := by
  have hlR : (rest.length : ℝ) / 500 ≤ 10 / 500 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlen) (by norm_num)
  have hnear : |x - a.1 / 1000| ≤ 1 / 2 ^ 37 → |60000 * realTable a rest x - 60000 * a.2| ≤ 1 / 500 := by
    intro hx
    have g := abs_le.mp (near_entry rest a x h hx)
    rw [abs_le]; constructor <;> linarith [g.1, g.2]
  simp only [limitFx, realLimit]
  split_ifs with hp hx hx
  · push_cast; rw [sub_self, abs_zero]; norm_num
  · have g := hnear (straddle a.1 p x hpx (Or.inl ⟨hp, not_le.mp hx⟩))
    push_cast; rw [abs_sub_comm]; exact g.trans (by norm_num)
  · have g := hnear (straddle a.1 p x hpx (Or.inr ⟨not_le.mp hp, hx⟩))
    refine (abs_sub_le _ (60000 * realTable a rest x) _).trans ((add_le_add
      (tableFx_error rest a p x h (not_le.mp hp).le hpx) g).trans (by linarith))
  · exact (tableFx_error rest a p x h (not_le.mp hp).le hpx).trans (by linarith)

/-- `cns_limit_minutes` and `cns_daily_limit_minutes`, from half a bar up. -/
theorem publishedLimits_error (p : ℤ) (x : ℝ) (hpx : |(p : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38) :
    |(limitFx cnsNodes p : ℝ) - 60000 * realLimit cnsNodes x| ≤ 3 / 5 ∧
      |(limitFx dailyNodes p : ℝ) - 60000 * realLimit dailyNodes x| ≤ 3 / 5 :=
  ⟨limitFx_error _ _ cnsNodes_ok (by decide) p x hpx,
    limitFx_error _ _ dailyNodes_ok (by decide) p x hpx⟩

/-- Every limit lies between the last entry's and the first one's. -/
theorem tableFx_range : ∀ (rest : List (ℕ × ℕ)) (a : ℕ × ℕ) (p : ℤ) (m : ℕ), TableOK a rest →
    millibarFx a.1 ≤ p → (∀ c ∈ a :: rest, m ≤ c.2) →
    60000 * (m : ℤ) ≤ tableFx a rest p ∧ tableFx a rest p ≤ 60000 * a.2 := by
  intro rest
  induction rest with
  | nil =>
    intro a p m _ _ hm
    have := hm a (by simp)
    simp only [tableFx]; omega
  | cons b rest ih =>
    intro a p m h hpa hm
    obtain ⟨-, -, h1, -, hr⟩ := h
    have hb := hm b (by simp)
    unfold tableFx
    split_ifs with hp
    · have := (cnsInterpFx_antitone (millibarFx a.1) (60000 * a.2) (millibarFx b.1) (60000 * b.2)
        p p (by omega) hpa le_rfl).2
      omega
    · have := ih b p m hr (not_le.mp hp).le (fun c hc => hm c (List.mem_cons_of_mem _ hc))
      omega

theorem cnsLimitFx_range (p : ℤ) :
    2700000 ≤ limitFx cnsNodes p ∧ limitFx cnsNodes p ≤ 43200000 := by
  change _ ≤ limitFx ((600, 720) :: cnsNodes.tail) p ∧ limitFx ((600, 720) :: cnsNodes.tail) p ≤ _
  simp only [limitFx]
  split_ifs with hp
  · norm_num
  · have := tableFx_range _ _ p 45 cnsNodes_ok (not_le.mp hp).le (by decide)
    push_cast at this; omega

end DecoSpec
