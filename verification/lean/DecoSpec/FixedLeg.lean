import DecoSpec.FixedLoop

/-! A depth change on a rebreather loop, in fixed point: `ramp_loop_unchecked`
and `loop_piece_unchecked` in `src/model.rs`.

The leg is cut at a whole millisecond near each boundary where the loop changes
character. The pieces' ends are the computed pressures at those milliseconds, so
the rate of the leg is exact, and a boundary is off by less than two
milliseconds of travel. Past a cut the code is on the wrong line for that long,
where the two lines have only just parted: `loopPiece_close` turns that into an
error of `(W + 1) / 2^28` bar at a rate of `W` bar a minute. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-! ### The leg's pressures -/

/-- `leg_pressure_at`: the computed ambient pressure `s` milliseconds into a leg of
`t`. -/
def legPressure (a₁ a₂ : ℤ) (t s : ℕ) : ℤ := a₁ + scaleFx (a₂ - a₁) (shareFx s t)

theorem legPressure_start (a₁ a₂ : ℤ) (t : ℕ) (ht : 0 < t) (ht1 : t < 2 ^ 32) :
    legPressure a₁ a₂ t 0 = a₁ := by
  have : shareFx 0 t = 0 := by
    unfold shareFx
    rw [ite_eq_right (by omega), divideMixed_small _ _ ht1 (by positivity)]; simp
  unfold legPressure
  rw [this]; simp [scaleFx]

theorem legPressure_end (a₁ a₂ : ℤ) (t : ℕ) (h : (a₂ - a₁).natAbs < 2 ^ 62) :
    legPressure a₁ a₂ t t = a₂ := by
  have : shareFx t t = 2 ^ 64 - 1 := by simp [shareFx]
  unfold legPressure
  rw [this, scaleFx_whole _ h]; ring

/-- The pressure moves one way along the leg. -/
theorem legPressure_mono (a₁ a₂ : ℤ) (t s s' : ℕ) (h : s ≤ s') :
    (a₁ ≤ a₂ → legPressure a₁ a₂ t s ≤ legPressure a₁ a₂ t s') ∧
      (a₂ ≤ a₁ → legPressure a₁ a₂ t s' ≤ legPressure a₁ a₂ t s) := by
  have := scaleFx_mono (a₂ - a₁) _ _ (shareFx_mono s s' t h)
  unfold legPressure
  exact ⟨fun h => by have := this.1 (by omega); omega,
    fun h => by have := this.2 (by omega); omega⟩

/-- It is within a step of the straight line. -/
theorem legPressure_error (a₁ a₂ : ℤ) (t s : ℕ) (ht : 0 < t) (ht1 : t < 2 ^ 32) (hs : s ≤ t)
    (hd : |((a₂ - a₁ : ℤ) : ℝ)| ≤ 2 ^ 45) :
    |(legPressure a₁ a₂ t s : ℝ) - (a₁ + ((a₂ - a₁ : ℤ) : ℝ) * (s / t))| ≤ 1 := by
  have h1 := scaleFx_error (a₂ - a₁) (shareFx s t)
  have h2 := shareFx_error_small s t ht ht1 hs
  unfold legPressure
  rw [Int.cast_add]
  set d := ((a₂ - a₁ : ℤ) : ℝ)
  have h3 : |d * ((shareFx s t : ℝ) / 2 ^ 64 - s / t)| ≤ 2 ^ 45 * (1 / 2 ^ 64) := by
    rw [abs_mul]; exact mul_le_mul hd h2 (abs_nonneg _) (by positivity)
  have := (abs_add_le _ _).trans (add_le_add h1 h3)
  rw [show (a₁ : ℝ) + (scaleFx (a₂ - a₁) (shareFx s t) : ℝ) - (a₁ + d * (s / t)) =
    (scaleFx (a₂ - a₁) (shareFx s t) : ℝ) - d * ((shareFx s t : ℝ) / 2 ^ 64) +
      d * ((shareFx s t : ℝ) / 2 ^ 64 - s / t) by ring]
  exact this.trans (by norm_num)

/-- `c` lies strictly between `p` and `q`. -/
def Between (p c q : ℤ) : Prop := (p < c ∧ c < q) ∨ (q < c ∧ c < p)

/-! ### Where the leg is cut -/

/-- `leg_time_at`, with the caller's `max(since)`: the millisecond the leg is cut at
for a boundary `c`. -/
def cutTime (a₁ a₂ c : ℤ) (t since : ℕ) : ℕ :=
  let near : ℤ := scaleFx t (shareFx (c - a₁).natAbs (a₂ - a₁).natAbs)
  let deep : ℤ := if legPressure a₁ a₂ t near.toNat < c then
    near + (if a₁ < a₂ then 1 else -1) else near
  max (min (max deep 0).toNat t) since

/-- How far in steps a cut may be from the pressure the leg is cut at: 25/16 of a
millisecond of travel, and a few steps. -/
def cutSlack (a₁ a₂ : ℤ) (t : ℕ) : ℤ := (25 * (a₂ - a₁).natAbs / (16 * t) + 3 : ℕ)

theorem cutTime_near (a₁ a₂ c : ℤ) (t since : ℕ) (ht : 0 < t) (ht1 : t ≤ 2 ^ 26) (hs : since ≤ t)
    (hd : |((a₂ - a₁ : ℤ) : ℝ)| ≤ 2 ^ 45) (hc : Between (legPressure a₁ a₂ t since) c a₂) :
    since ≤ cutTime a₁ a₂ c t since ∧ cutTime a₁ a₂ c t since ≤ t ∧
      |c - legPressure a₁ a₂ t (cutTime a₁ a₂ c t since)| ≤ cutSlack a₁ a₂ t := by
  have hdN : (a₂ - a₁).natAbs ≤ 2 ^ 45 := by
    have h : ((a₂ - a₁).natAbs : ℝ) ≤ ((2 ^ 45 : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; cast_powers; exact hd
    exact Nat.cast_le.mp h
  have hstart := legPressure_start a₁ a₂ t ht (by omega)
  have hend := legPressure_end a₁ a₂ t (by omega)
  -- The cut lies on the whole leg.
  have hms := legPressure_mono a₁ a₂ t 0 since (Nat.zero_le _)
  have hme := legPressure_mono a₁ a₂ t since t hs
  rw [hstart] at hms
  rw [hend] at hme
  have hc' : Between a₁ c a₂ := by unfold Between at hc ⊢; omega
  set D := (a₂ - a₁).natAbs
  set part := (c - a₁).natAbs
  have hD : 0 < D := by unfold Between at hc'; omega
  have hpart : part ≤ D := by unfold Between at hc'; omega
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht26 : (t : ℝ) ≤ 2 ^ 26 := by
    have h := (Nat.cast_le (α := ℝ)).mpr ht1; cast_powers at h; exact h
  set θ := (t : ℝ) * (part / D)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ t := by
    have : (part : ℝ) / D ≤ 1 := by rw [div_le_one hDR]; exact_mod_cast hpart
    exact mul_le_of_le_one_right htR.le this
  -- The nearest millisecond, then one step either way.
  set near : ℤ := scaleFx t (shareFx part D)
  have hnear : |(near : ℝ) - θ| ≤ 9 / 16 := by
    have h1 := scaleFx_error t (shareFx part D)
    have h2 := shareFx_error part D hD hpart
    rw [Int.cast_natCast] at h1
    have h3 : |(t : ℝ) * ((shareFx part D : ℝ) / 2 ^ 64 - part / D)| ≤ 2 ^ 26 * (1 / 2 ^ 30) := by
      rw [abs_mul, abs_of_pos htR]; exact mul_le_mul ht26 h2 (abs_nonneg _) (by positivity)
    have := (abs_add_le _ _).trans (add_le_add h1 h3)
    rw [show (near : ℝ) - θ = near - t * ((shareFx part D : ℝ) / 2 ^ 64) +
      t * ((shareFx part D : ℝ) / 2 ^ 64 - part / D) by ring]
    exact this.trans (by norm_num)
  set deep : ℤ := if legPressure a₁ a₂ t near.toNat < c then
    near + (if a₁ < a₂ then 1 else -1) else near
  have hdeep : |(deep : ℝ) - θ| ≤ 25 / 16 := by
    have hstep : deep - near ≤ 1 ∧ near - deep ≤ 1 := by
      simp only [deep]; split_ifs <;> omega
    have h1 : (deep : ℝ) - near ≤ 1 := by exact_mod_cast hstep.1
    have h2 : (near : ℝ) - deep ≤ 1 := by exact_mod_cast hstep.2
    rw [abs_le] at hnear ⊢; constructor <;> linarith [hnear.1, hnear.2]
  set w := min (max deep 0).toNat t
  have hwt : w ≤ t := min_le_right _ _
  have hw : |(w : ℝ) - θ| ≤ 25 / 16 := by
    have hwi : (w : ℤ) = min (max deep 0) t := by simp only [w]; omega
    have hwr : (w : ℝ) = min (max (deep : ℝ) 0) t := by
      rw [← Int.cast_natCast (R := ℝ) w, hwi]; push_cast; rfl
    rw [hwr]
    rw [abs_le] at hdeep ⊢
    constructor
    · have : θ - 25 / 16 ≤ min (max (deep : ℝ) 0) t :=
        le_min (le_max_of_le_left (by linarith [hdeep.1])) (by linarith)
      linarith
    · have : min (max (deep : ℝ) 0) t ≤ θ + 25 / 16 :=
        (min_le_left _ _).trans (max_le (by linarith [hdeep.2]) (by linarith))
      linarith
  -- The pressure at `w` is close to the cut.
  have hcθ : (c : ℝ) = a₁ + ((a₂ - a₁ : ℤ) : ℝ) * (θ / t) := by
    have hratio : θ / t = part / D := by simp only [θ]; field_simp
    rw [hratio]
    have hDc : (D : ℝ) = |((a₂ - a₁ : ℤ) : ℝ)| := by simp only [D]; rw [Nat.cast_natAbs, Int.cast_abs]
    have hpc : (part : ℝ) = |((c - a₁ : ℤ) : ℝ)| := by
      simp only [part]; rw [Nat.cast_natAbs, Int.cast_abs]
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have p1 : (0 : ℝ) < ((a₂ - a₁ : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < a₂ - a₁)
      have p2 : (0 : ℝ) < ((c - a₁ : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < c - a₁)
      rw [hDc, hpc, abs_of_pos p1, abs_of_pos p2, mul_div_cancel₀ _ (ne_of_gt p1)]
      push_cast; ring
    · have p1 : ((a₂ - a₁ : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : a₂ - a₁ < 0)
      have p2 : ((c - a₁ : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : c - a₁ < 0)
      rw [hDc, hpc, abs_of_neg p1, abs_of_neg p2, neg_div_neg_eq,
        mul_div_cancel₀ _ (ne_of_lt p1)]
      push_cast; ring
  have hXw : |c - legPressure a₁ a₂ t w| ≤ cutSlack a₁ a₂ t := by
    have he := legPressure_error a₁ a₂ t w ht (by omega) hwt hd
    have hDc : |((a₂ - a₁ : ℤ) : ℝ)| = D := by simp only [D]; rw [Nat.cast_natAbs, Int.cast_abs]
    have h1 : |((a₂ - a₁ : ℤ) : ℝ) * (θ / t) - ((a₂ - a₁ : ℤ) : ℝ) * (w / t)| ≤
        25 * D / (16 * t) := by
      rw [← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos htR, hDc, abs_sub_comm]
      calc (D : ℝ) * (|(w : ℝ) - θ| / t) ≤ D * (25 / 16 / t) := by gcongr
        _ = 25 * D / (16 * t) := by field_simp
    have hfl := natDiv_real (25 * D) (16 * t) (by omega)
    rw [Nat.cast_mul, Nat.cast_mul] at hfl
    norm_num only [Nat.cast_ofNat] at hfl
    have hR : |((c - legPressure a₁ a₂ t w : ℤ) : ℝ)| < ((cutSlack a₁ a₂ t : ℤ) : ℝ) := by
      unfold cutSlack
      rw [Int.cast_natCast, Nat.cast_add, Int.cast_sub]
      rw [abs_le] at he h1
      rw [hcθ, abs_lt]
      push_cast at he h1 ⊢
      constructor <;> linarith [he.1, he.2, h1.1, h1.2, hfl.1, hfl.2]
    exact_mod_cast hR.le
  have hcut : cutTime a₁ a₂ c t since = max w since := rfl
  rw [hcut]
  refine ⟨le_max_right _ _, max_le hwt hs, ?_⟩
  rcases le_total since w with h | h
  · rw [max_eq_left h]; exact hXw
  · rw [max_eq_right h]
    have := legPressure_mono a₁ a₂ t w since h
    unfold Between at hc
    rw [abs_le] at hXw ⊢
    omega

/-! ### One piece -/

theorem tdiv_middle (p q : ℤ) : |2 * (p + (q - p).tdiv 2) - (p + q)| ≤ 1 := by
  rcases le_total 0 (q - p) with h | h
  · rw [Int.tdiv_eq_ediv_of_nonneg h, abs_le]; omega
  · have : (q - p).tdiv 2 = -((p - q) / 2) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ p - q), ← Int.neg_tdiv]; congr 1; ring
    rw [this, abs_le]; omega

/-- A piece whose cuts lie near its ends runs past a cut only near its ends, and
not far. -/
theorem piece_overrun (cs cd p q G : ℤ) (x : ℝ) (hG : 0 ≤ G)
    (hcs : Between p cs q → |cs - p| ≤ G ∨ |cs - q| ≤ G)
    (hcd : Between p cd q → |cd - p| ≤ G ∨ |cd - q| ≤ G)
    (hx : ((p : ℝ) ≤ x ∧ x ≤ q) ∨ ((q : ℝ) ≤ x ∧ x ≤ p)) :
    overrun cs cd (p + (q - p).tdiv 2) x ≤ 2 * ((G : ℝ) + 2) ∧
      ((G : ℝ) + 2 ≤ |x - p| → (G : ℝ) + 2 ≤ |x - q| →
        overrun cs cd (p + (q - p).tdiv 2) x ≤ 0) := by
  have hGR : (0 : ℝ) ≤ G := by exact_mod_cast hG
  set m := p + (q - p).tdiv 2
  have hm : |(m : ℝ) - ((p : ℝ) + q) / 2| ≤ 1 := by
    have h := tdiv_middle p q
    have h' : |2 * (m : ℝ) - (p + q)| ≤ 1 := by exact_mod_cast h
    rw [abs_le] at h' ⊢; constructor <;> linarith [h'.1, h'.2]
  have conv : ∀ c : ℤ, (Between p c q → |c - p| ≤ G ∨ |c - q| ≤ G) →
      (((p : ℝ) < c ∧ (c : ℝ) < q) ∨ ((q : ℝ) < c ∧ (c : ℝ) < p) →
        |(c : ℝ) - p| ≤ G ∨ |(c : ℝ) - q| ≤ G) := by
    intro c h hb
    have hb' : Between p c q := by unfold Between; exact_mod_cast hb
    rcases h hb' with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have up := fun (c : ℤ) (hc : m ≤ c) h => cut_overrun (p : ℝ) q m x c G 1 one_pos hGR hm
    (by exact_mod_cast hc) hx (conv c h)
  have dn := fun (c : ℤ) (hc : c ≤ m) h => cut_overrun_deep (p : ℝ) q m x c G 1 one_pos hGR hm
    (by exact_mod_cast hc) hx (conv c h)
  rw [show (G : ℝ) + 2 * 1 = G + 2 by ring] at up dn
  have h0 : (0 : ℝ) ≤ G + 2 := by linarith
  unfold overrun
  split_ifs with h1 h2
  · obtain ⟨a, b⟩ := up cs h1 hcs
    exact ⟨by linarith [max_le h0 a], fun e f => max_le le_rfl (by linarith [b e f])⟩
  · obtain ⟨a, b⟩ := dn cd h2 hcd
    exact ⟨by linarith [max_le h0 a], fun e f => max_le le_rfl (by linarith [b e f])⟩
  · push Not at h1 h2
    obtain ⟨a, b⟩ := dn cs h1.le hcs
    obtain ⟨a', b'⟩ := up cd h2.le hcd
    refine ⟨by linarith [max_le h0 a, max_le h0 a'], fun e f => ?_⟩
    have r1 : max 0 ((cs : ℝ) - x) ≤ 0 := max_le le_rfl (by linarith [b e f])
    have r2 : max 0 (x - (cd : ℝ)) ≤ 0 := max_le le_rfl (by linarith [b' e f])
    linarith

/-- `loop_piece_unchecked` for one gas: the line picked at the middle, taken from
one end to the other. -/
def loopPiece (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (P p q : ℤ) (n : ℕ) : ℤ :=
  let drive := loopDrive sp o2 he helium (p + (q - p).tdiv 2)
  fxStep P (inspiredFx (p - drive.1) drive.2) (inspiredFx (q - drive.1) drive.2) n h

/-- An inspired pressure lies between zero and the pressure it is a share of, to
within a step. -/
theorem inspiredFx_range (x : ℤ) (f : ℕ) (hf : f ≤ 2 ^ 31) (lo hi : ℝ) (h0 : lo ≤ 0) (h1 : 0 ≤ hi)
    (hlo : lo ≤ x - vapourFx) (hhi : (x : ℝ) - vapourFx ≤ hi) :
    lo - 1 ≤ inspiredFx x f ∧ (inspiredFx x f : ℝ) ≤ hi + 1 := by
  have he := abs_le.mp (portionFx_error (x - vapourFx) f)
  have hf' : (f : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr hf; cast_powers at h; exact h
  have hf0 : (0 : ℝ) ≤ f / 2 ^ 31 := by positivity
  rw [Int.cast_sub] at he
  unfold inspiredFx
  set v := (x : ℝ) - vapourFx
  set g := (f : ℝ) / 2 ^ 31
  constructor <;> nlinarith [he.1, he.2]

theorem loopDrive_range (sp : ℤ) (o2 he : ℕ) (helium : Bool) (m : ℤ) (hsp : 0 ≤ sp)
    (hsum : o2 + he ≤ 2 ^ 31) :
    0 ≤ (loopDrive sp o2 he helium m).1 ∧ (loopDrive sp o2 he helium m).1 ≤ sp ∧
      (loopDrive sp o2 he helium m).2 ≤ 2 ^ 31 := by
  unfold loopDrive
  split_ifs
  · exact ⟨le_rfl, hsp, Nat.zero_le _⟩
  · exact ⟨le_rfl, hsp, gasShare_le _ _ _ hsum⟩
  · exact ⟨hsp, le_rfl, gasShare_le _ _ _ (by simpa using heliumShare_le o2 he)⟩

theorem msRate_le (h : ℕ) (hh : 60000 ≤ h) : msRate h ≤ 7 / 10 := by
  have hL := log_two_rough
  have hhR : (60000 : ℝ) ≤ h := by exact_mod_cast hh
  unfold msRate decayRate minutes
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ h / 60000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  nlinarith [hL.2]

/-- What one piece of a leg at up to `W` bar a minute may add. -/
noncomputable def pieceBudget (W : ℝ) (t : ℕ) : ℝ := rampBudget t + (W + 1) / 2 ^ 28

theorem rampBudget_mono (n t : ℕ) (h : n ≤ t) : rampBudget n ≤ rampBudget t := by
  unfold rampBudget
  have : (n : ℝ) ≤ t := by exact_mod_cast h
  gcongr

theorem stepBudget_le (A E : ℤ) (n t : ℕ) (h : n ≤ t) :
    (if A = E then holdBudget n else rampBudget n) ≤ rampBudget t := by
  split_ifs
  · exact (holdBudget_le_ramp n).trans (rampBudget_mono n t h)
  · exact rampBudget_mono n t h

/-- The time spent past a cut: within `a` of the ends of a piece of `T` minutes. -/
private theorem overrun_time (M v T k W : ℝ) (hv : 0 < v) (hT : 0 < T) (hM : 0 ≤ M) (hk : k ≤ 7 / 10) (hMv : M / v ≤ 8 / 5 / 60000) (hMW : M ≤ 8 / 5 / 60000 * (W + 1)) :
    0 ≤ min (M / v) (T / 2) ∧ min (M / v) (T / 2) ≤ T - min (M / v) (T / 2) ∧
      k * (min (M / v) (T / 2) + (T - (T - min (M / v) (T / 2)))) * (2 * M) ≤ (W + 1) / 2 ^ 28 := by
  have ha0 : 0 ≤ min (M / v) (T / 2) := le_min (by positivity) (by positivity)
  have ha1 := min_le_left (M / v) (T / 2)
  have ha2 := min_le_right (M / v) (T / 2)
  set a := min (M / v) (T / 2)
  refine ⟨ha0, by linarith, ?_⟩
  have h1 : k * (a + (T - (T - a))) ≤ 7 / 10 * (2 * (8 / 5 / 60000)) :=
    mul_le_mul hk (by linarith) (by linarith) (by norm_num)
  calc _ ≤ 7 / 10 * (2 * (8 / 5 / 60000)) * (2 * (8 / 5 / 60000 * (W + 1))) :=
        mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
    _ ≤ (W + 1) / 2 ^ 28 := by
        have : 0 ≤ W + 1 := by nlinarith
        rw [div_eq_mul_inv]
        nlinarith [show (7 / 10 * (2 * (8 / 5 / 60000)) * (2 * (8 / 5 / 60000)) : ℝ) ≤ (2 ^ 28)⁻¹ by
          norm_num]

set_option maxHeartbeats 1000000 in
/-- One piece of a leg, from `s` to `s'` milliseconds, against the real loop over
the same time. `J` is the real inspired pressure along the leg. -/
theorem loopPiece_close (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (a₁ a₂ : ℤ) (t s s' : ℕ)
    (P : ℤ) (y W : ℝ) (J : ℝ → ℝ)
    (hsp : 0 ≤ sp) (hsp1 : sp ≤ 2 ^ 43) (ho : o2 ≤ 2 ^ 30) (hsum : o2 + he ≤ 2 ^ 31)
    (hh : 60000 ≤ h) (hh1 : h ≤ 2 ^ 26) (ht : 0 < t) (ht1 : t ≤ 2 ^ 26) (hs : s ≤ s') (hs' : s' ≤ t)
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ 17 * 2 ^ 40) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ 17 * 2 ^ 40) (hW0 : 0 ≤ W)
    (hW : |((a₂ - a₁ : ℤ) : ℝ)| / 2 ^ 40 ≤ (W + 1) * minutes t) (hJc : Continuous J)
    (hJ : ∀ τ ∈ Set.Icc 0 (minutes t), |J τ - realLoopAt ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31)
      ((he : ℝ) / 2 ^ 31) helium ((a₁ + ((a₂ - a₁ : ℤ) : ℝ) * (τ / minutes t)) / 2 ^ 40)| ≤
        2 / 2 ^ 40)
    (hcs : Between (legPressure a₁ a₂ t s) (shallowCutFx sp) (legPressure a₁ a₂ t s') →
      |shallowCutFx sp - legPressure a₁ a₂ t s| ≤ cutSlack a₁ a₂ t ∨
        |shallowCutFx sp - legPressure a₁ a₂ t s'| ≤ cutSlack a₁ a₂ t)
    (hcd : Between (legPressure a₁ a₂ t s) (deepCutFx sp o2) (legPressure a₁ a₂ t s') →
      |deepCutFx sp o2 - legPressure a₁ a₂ t s| ≤ cutSlack a₁ a₂ t ∨
        |deepCutFx sp o2 - legPressure a₁ a₂ t s'| ≤ cutSlack a₁ a₂ t)
    (hY0 : 0 ≤ tensionRun y J (msRate h) (minutes s))
    (hY1 : tensionRun y J (msRate h) (minutes s) ≤ 16)
    (hP : |(P : ℝ) / 2 ^ 40 - tensionRun y J (msRate h) (minutes s)| ≤ 1 / 2) :
    |(loopPiece sp o2 he helium h P (legPressure a₁ a₂ t s) (legPressure a₁ a₂ t s') (s' - s) : ℝ) /
      2 ^ 40 - tensionRun y J (msRate h) (minutes s')| ≤
        max |(P : ℝ) / 2 ^ 40 - tensionRun y J (msRate h) (minutes s)| (1 / 2 ^ 26) +
          pieceBudget W t := by
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have hB0 : 0 ≤ pieceBudget W t := by
    have := rampBudget_nonneg t
    unfold pieceBudget; positivity
  rcases eq_or_lt_of_le hs with heq | hlt
  · subst heq
    simp only [loopPiece, Nat.sub_self, fxStep, ite_true]
    linarith [le_max_left |(P : ℝ) / 2 ^ 40 - tensionRun y J (msRate h) (minutes s)| (1 / 2 ^ 26)]
  -- Times.
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  set n' := n + 1
  have hsn : s + n + 1 = s + n' := by omega
  rw [hsn] at *
  rw [Nat.add_sub_cancel_left]
  have hn : 0 < n' := by omega
  have hnR : (1 : ℝ) ≤ n' := by exact_mod_cast hn
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hT : 0 < minutes n' := by unfold minutes; positivity
  have hTt : 0 < minutes t := by unfold minutes; positivity
  have hsplit : minutes (s + n') = minutes s + minutes n' := by
    unfold minutes; push_cast; ring
  have hsn_le : minutes s + minutes n' ≤ minutes t := by
    rw [← hsplit]; unfold minutes
    have : ((s + n' : ℕ) : ℝ) ≤ t := by exact_mod_cast hs'
    gcongr
  have hs0 := minutes_nonneg s
  rw [hsplit, tensionRun_split y J _ _ _ hJc]
  set Y := tensionRun y J (msRate h) (minutes s)
  -- Pressures.
  have hdR : |((a₂ - a₁ : ℤ) : ℝ)| ≤ 2 ^ 45 := by
    have : |a₂ - a₁| ≤ 2 ^ 45 := by rw [abs_le]; omega
    exact_mod_cast this
  have hrange : ∀ r ≤ t, 0 ≤ legPressure a₁ a₂ t r ∧ legPressure a₁ a₂ t r ≤ 17 * 2 ^ 40 := by
    intro r hr
    have m1 := legPressure_mono a₁ a₂ t 0 r (Nat.zero_le _)
    have m2 := legPressure_mono a₁ a₂ t r t hr
    rw [legPressure_start a₁ a₂ t ht (by omega)] at m1
    rw [legPressure_end a₁ a₂ t (by omega)] at m2
    omega
  have hpe := legPressure_error a₁ a₂ t s ht (by omega) (by omega) hdR
  have hqe := legPressure_error a₁ a₂ t (s + n') ht (by omega) hs' hdR
  have hpr := hrange s (by omega)
  have hqr := hrange (s + n') hs'
  set d := ((a₂ - a₁ : ℤ) : ℝ)
  set p := legPressure a₁ a₂ t s
  set q := legPressure a₁ a₂ t (s + n')
  set G := cutSlack a₁ a₂ t
  have hG0 : 0 ≤ G := Int.natCast_nonneg _
  have hm46 : p + (q - p).tdiv 2 ≤ 2 ^ 46 := by
    have := abs_le.mp (tdiv_middle p q); omega
  obtain ⟨w, σ, hline, hgap⟩ := loopDrive_spec sp o2 he helium (p + (q - p).tdiv 2) hsp hsp1 ho hsum
    hm46
  obtain ⟨hd0, hd1, hd2⟩ := loopDrive_range sp o2 he helium (p + (q - p).tdiv 2) hsp hsum
  unfold loopPiece
  set drive := loopDrive sp o2 he helium (p + (q - p).tdiv 2)
  simp only []
  set A := inspiredFx (p - drive.1) drive.2
  set E := inspiredFx (q - drive.1) drive.2
  have hAE : ∀ x : ℤ, 0 ≤ x → x ≤ 17 * 2 ^ 40 →
      -(9 * 2 ^ 40) ≤ (inspiredFx (x - drive.1) drive.2 : ℝ) ∧
        (inspiredFx (x - drive.1) drive.2 : ℝ) ≤ 17 * 2 ^ 40 + 1 := by
    intro x hx0 hx1
    have hvv : vapourFx = 68939379062 := rfl
    have l1 : (-(9 * 2 ^ 40) + 1 : ℤ) ≤ x - drive.1 - vapourFx := by omega
    have l2 : x - drive.1 - vapourFx ≤ (17 * 2 ^ 40 : ℤ) := by omega
    have l1' : -(9 * 2 ^ 40) + 1 ≤ ((x - drive.1 : ℤ) : ℝ) - vapourFx := by exact_mod_cast l1
    have l2' : ((x - drive.1 : ℤ) : ℝ) - vapourFx ≤ 17 * 2 ^ 40 := by exact_mod_cast l2
    have := inspiredFx_range (x - drive.1) drive.2 hd2 _ _ (by norm_num) (by positivity) l1' l2'
    constructor <;> linarith [this.1, this.2]
  have hAr := hAE p hpr.1 hpr.2
  have hEr := hAE q hqr.1 hqr.2
  have hPr : -(1 / 2 * 2 ^ 40) ≤ (P : ℝ) ∧ (P : ℝ) ≤ 33 / 2 * 2 ^ 40 := by
    have := abs_le.mp hP
    have e : (P : ℝ) = P / 2 ^ 40 * 2 ^ 40 := by field_simp
    rw [e]
    constructor
    · rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hu.le
    · exact mul_le_mul_of_nonneg_right (by linarith) hu.le
  have hAP : |((A - P : ℤ) : ℝ)| ≤ 32 * 2 ^ 40 := by
    rw [Int.cast_sub, abs_le]; constructor <;> linarith [hAr.1, hAr.2, hPr.1, hPr.2]
  have hEA : |((E - A : ℤ) : ℝ)| ≤ 32 * 2 ^ 40 := by
    rw [Int.cast_sub, abs_le]; constructor <;> linarith [hAr.1, hAr.2, hEr.1, hEr.2]
  -- The computed pressure along the piece, in steps.
  set x : ℝ → ℝ := fun τ => p + ((q : ℝ) - p) / minutes n' * τ
  have hxw : ∀ τ ∈ Set.Icc 0 (minutes n'), ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1 ∧ x τ = p + (q - p) * g :=
    fun τ hτ => ⟨τ / minutes n', div_nonneg hτ.1 hT.le, (div_le_one hT).mpr hτ.2, by
      simp only [x]; ring⟩
  have hxb : ∀ τ ∈ Set.Icc 0 (minutes n'), ((p : ℝ) ≤ x τ ∧ x τ ≤ q) ∨ ((q : ℝ) ≤ x τ ∧ x τ ≤ p) := by
    intro τ hτ
    obtain ⟨g, g0, g1, hg⟩ := hxw τ hτ
    rw [hg]
    rcases le_total (p : ℝ) q with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have hqR : (q : ℝ) ≤ 17 * 2 ^ 40 := by exact_mod_cast hqr.2
  have hpR : (p : ℝ) ≤ 17 * 2 ^ 40 := by exact_mod_cast hpr.2
  set over := overrun (shallowCutFx sp) (deepCutFx sp o2) (p + (q - p).tdiv 2)
  have hkey : ∀ τ ∈ Set.Icc 0 (minutes n'),
      |fxLine A E (minutes n') τ - J (minutes s + τ)| ≤ 1 / 2 ^ 27 + (over (x τ) + 7) / 2 ^ 40 := by
    intro τ hτ
    have hxτ : x τ ≤ 17 * 2 ^ 40 := by rcases hxb τ hτ with h | h <;> linarith [h.2]
    -- The code's line against the exact one.
    have e1 : |fxLine A E (minutes n') τ - loopLine w σ (x τ / 2 ^ 40)| ≤ 1 / 2 ^ 27 := by
      have := line_close (minutes n') (A / 2 ^ 40) (E / 2 ^ 40) (loopLine w σ (p / 2 ^ 40))
        (loopLine w σ (q / 2 ^ 40)) _ τ hτ (hline p hpr.1 hpr.2) (hline q hqr.1 hqr.2)
      rw [show loopLine w σ (p / 2 ^ 40) + (loopLine w σ (q / 2 ^ 40) - loopLine w σ (p / 2 ^ 40)) /
        minutes n' * τ = loopLine w σ (x τ / 2 ^ 40) by simp only [loopLine, x]; ring] at this
      exact this
    have e2 := hgap (x τ) hxτ
    -- The computed pressure against the leg's.
    set ℓ := (a₁ : ℝ) + d * ((minutes s + τ) / minutes t)
    have e3 : |x τ - ℓ| ≤ 1 := by
      have := line_close (minutes n') p q (a₁ + d * (s / t)) (a₁ + d * (((s + n' : ℕ) : ℝ) / t))
        1 τ hτ hpe hqe
      rw [show (a₁ : ℝ) + d * (s / t) + (a₁ + d * (((s + n' : ℕ) : ℝ) / t) - (a₁ + d * (s / t))) /
        minutes n' * τ = ℓ by simp only [ℓ, minutes]; push_cast; field_simp; ring] at this
      exact this
    have hSP : (0 : ℝ) ≤ (sp : ℝ) / 2 ^ 40 := by
      have : (0 : ℝ) ≤ sp := by exact_mod_cast hsp
      positivity
    have hO1 : (o2 : ℝ) / 2 ^ 31 ≤ 1 / 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr ho; cast_powers at h
      rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 30 = 1 / 2 * 2 ^ 31 by norm_num]
    have hOH : (o2 : ℝ) / 2 ^ 31 + he / 2 ^ 31 ≤ 1 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hsum; cast_powers at h
      rw [← add_div, div_le_one (by positivity)]; exact h
    have e4 := realLoopAt_lipschitz ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31)
      helium hSP (by positivity) hOH (by positivity) hO1 (x τ / 2 ^ 40) (ℓ / 2 ^ 40)
    have e4' : |x τ / 2 ^ 40 - ℓ / 2 ^ 40| ≤ 1 / 2 ^ 40 := by
      rw [← sub_div, abs_div, abs_of_pos hu]; exact div_le_div_of_nonneg_right e3 hu.le
    have e5 := hJ (minutes s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [abs_sub_comm] at e5
    have t1 := abs_sub_le (fxLine A E (minutes n') τ) (loopLine w σ (x τ / 2 ^ 40))
      (J (minutes s + τ))
    have t2 := abs_sub_le (loopLine w σ (x τ / 2 ^ 40)) (realLoopAt ((sp : ℝ) / 2 ^ 40)
      ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) helium (x τ / 2 ^ 40)) (J (minutes s + τ))
    have t3 := abs_sub_le (realLoopAt ((sp : ℝ) / 2 ^ 40)
      ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) helium (x τ / 2 ^ 40)) (realLoopAt ((sp : ℝ) / 2 ^ 40)
      ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) helium (ℓ / 2 ^ 40)) (J (minutes s + τ))
    have hsumup : (over (x τ) + 4) / 2 ^ 40 + (1 / 2 ^ 40 + 2 / 2 ^ 40) =
      (over (x τ) + 7) / 2 ^ 40 := by ring
    linarith
  have hover := fun τ hτ => piece_overrun (shallowCutFx sp) (deepCutFx sp o2) p q G (x τ) hG0 hcs hcd
    (hxb τ hτ)
  have hJ' : Continuous (fun τ => J (minutes s + τ)) := by fun_prop
  have hbud := stepBudget_le A E n' t (by omega)
  have hn50 : n' ≤ 2 ^ 50 := by omega
  have hsmall : (1 : ℝ) / 2 ^ 27 + 7 / 2 ^ 40 + 1 / 2 ^ 28 ≤ 1 / 2 ^ 26 := by norm_num
  have hGR : (0 : ℝ) ≤ G := by exact_mod_cast hG0
  by_cases hM : 2 * (((G : ℝ) + 2) / 2 ^ 40) ≤ 1 / 2 ^ 28
  · -- Too slow a leg for a cut to matter.
    have hall : ∀ τ ∈ Set.Icc 0 (minutes n'),
        |fxLine A E (minutes n') τ - J (minutes s + τ)| ≤ 1 / 2 ^ 26 := by
      intro τ hτ
      have h1 : over (x τ) / 2 ^ 40 ≤ 2 * (((G : ℝ) + 2) / 2 ^ 40) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hover τ hτ).1 hu.le
      have h2 := hkey τ hτ
      rw [add_div] at h2
      linarith
    have := fxStep_close_steady P A E n' h Y _ _ hn50 (by omega) hh1 hAP hEA hJ' hall
    have hW2 : 0 ≤ (W + 1) / 2 ^ 28 := by positivity
    unfold pieceBudget
    linarith
  · push Not at hM
    -- Speeds, in bar and minutes.
    set M := ((G : ℝ) + 2) / 2 ^ 40
    set v := |(q : ℝ) - p| / 2 ^ 40 / minutes n'
    have hM0 : 0 ≤ M := by positivity
    set r := |d| / t
    have hr0 : 0 ≤ r := by positivity
    have hGr : (G : ℝ) + 2 ≤ 25 / 16 * r + 5 := by
      have hfl := (natDiv_real (25 * (a₂ - a₁).natAbs) (16 * t) (by omega)).2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] at hfl
      norm_num only [Nat.cast_ofNat] at hfl
      simp only [G, cutSlack]
      rw [Int.cast_natCast, Nat.cast_add]
      have e : (25 * |d|) / (16 * (t : ℝ)) = 25 / 16 * r := by simp only [r]; field_simp
      rw [e] at hfl
      norm_num only [Nat.cast_ofNat]
      linarith
    have hr : 1000 ≤ r := by
      have h1 : 1 / 2 ^ 29 < M := by
        rw [show (1 : ℝ) / 2 ^ 29 = 1 / 2 ^ 28 / 2 by norm_num]; linarith
      have h2 : (1 : ℝ) / 2 ^ 29 * 2 ^ 40 < G + 2 := (lt_div_iff₀ hu).mp h1
      norm_num at h2
      linarith
    have hqp : r * n' - 2 ≤ |(q : ℝ) - p| := by
      have h1 : d * (((s + n' : ℕ) : ℝ) / t) - d * (s / t) = d / t * n' := by push_cast; ring
      have h2 : |d / t * n'| = r * n' := by
        rw [abs_mul, abs_div, abs_of_pos htR, abs_of_pos (by linarith : (0 : ℝ) < n')]
      have h3 : |d / t * n'| ≤ |(q : ℝ) - p| + 2 := by
        rw [← h1]
        have := abs_le.mp hpe
        have := abs_le.mp hqe
        have := neg_abs_le ((q : ℝ) - p)
        have := le_abs_self ((q : ℝ) - p)
        rw [abs_le]; constructor <;> linarith
      linarith
    have hqp0 : 0 < |(q : ℝ) - p| := by nlinarith
    have hv : 0 < v := by positivity
    have hMv : M / v ≤ 8 / 5 / 60000 := by
      have e : M / v = (G + 2) * n' / (|(q : ℝ) - p| * 60000) := by
        simp only [M, v, minutes]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have h1 : ((G : ℝ) + 2) * n' ≤ (25 / 16 * r + 5) * n' :=
        mul_le_mul_of_nonneg_right hGr (by linarith)
      have h2 : (25 / 16 * r + 5) * n' ≤ 8 / 5 * (r * n' - 2) := by nlinarith
      linarith
    have hMW : M ≤ 8 / 5 / 60000 * (W + 1) := by
      have h1 : (G : ℝ) + 2 ≤ 8 / 5 * r := by linarith
      have h2 : r / 2 ^ 40 ≤ (W + 1) / 60000 := by
        have : |d| / 2 ^ 40 ≤ (W + 1) * (t / 60000) := hW
        simp only [r]
        rw [div_right_comm, div_le_iff₀ htR]; linarith
      calc M ≤ 8 / 5 * r / 2 ^ 40 := div_le_div_of_nonneg_right h1 hu.le
        _ = 8 / 5 * (r / 2 ^ 40) := by ring
        _ ≤ 8 / 5 * ((W + 1) / 60000) := by gcongr
        _ = _ := by ring
    obtain ⟨z0, z1, z2⟩ := overrun_time M v (minutes n') (msRate h) W hv hT hM0
      (msRate_le h hh) hMv hMW
    set a := min (M / v) (minutes n' / 2)
    have hdist : ∀ τ ∈ Set.Icc 0 (minutes n'),
        |x τ - p| = v * τ * 2 ^ 40 ∧ |x τ - q| = v * (minutes n' - τ) * 2 ^ 40 := by
      intro τ hτ
      constructor
      · rw [show x τ - p = (q - p) * (τ / minutes n') by simp only [x]; ring, abs_mul,
          abs_of_nonneg (div_nonneg hτ.1 hT.le)]
        simp only [v]; field_simp
      · rw [show x τ - q = -((q - p) * ((minutes n' - τ) / minutes n')) by
          simp only [x]; field_simp; ring, abs_neg, abs_mul,
          abs_of_nonneg (div_nonneg (by linarith [hτ.2]) hT.le)]
        simp only [v]; field_simp
    have hMs : M * 2 ^ 40 = G + 2 := by simp only [M]; field_simp
    have hmid : a < minutes n' - a → ∀ τ ∈ Set.Icc a (minutes n' - a),
        |fxLine A E (minutes n') τ - J (minutes s + τ)| ≤ 1 / 2 ^ 26 := by
      intro hlt τ hτ
      have ha : a = M / v := by
        rcases min_cases (M / v) (minutes n' / 2) with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exfalso; have : a = minutes n' / 2 := h
          linarith
      have hτ' : τ ∈ Set.Icc 0 (minutes n') := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      obtain ⟨d1, d2⟩ := hdist τ hτ'
      have hva : v * a = M := by rw [ha]; field_simp
      have b1 : (G : ℝ) + 2 ≤ |x τ - p| := by
        rw [d1, ← hMs, ← hva]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ.1 hv.le) hu.le
      have b2 : (G : ℝ) + 2 ≤ |x τ - q| := by
        rw [d2, ← hMs, ← hva]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hv.le) hu.le
      have h1 : over (x τ) / 2 ^ 40 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        ((hover τ hτ').2 b1 b2) hu.le
      have h2 := hkey τ hτ'
      rw [add_div] at h2
      have : (0 : ℝ) < 1 / 2 ^ 28 := by positivity
      linarith
    have hall : ∀ τ ∈ Set.Icc 0 (minutes n'),
        |fxLine A E (minutes n') τ - J (minutes s + τ)| ≤ 1 / 2 ^ 26 + 2 * M := by
      intro τ hτ
      have h1 : over (x τ) / 2 ^ 40 ≤ 2 * M := by
        simp only [M]
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hover τ hτ).1 hu.le
      have h2 := hkey τ hτ
      rw [add_div] at h2
      have : (0 : ℝ) < 1 / 2 ^ 28 := by positivity
      linarith
    have := fxStep_close P A E n' h Y _ (2 * M) a (minutes n' - a) _ hn50 (by omega) hh1 hAP hEA hJ'
      z0 z1 (by linarith) (by linarith) hmid hall
    unfold pieceBudget
    linarith

end DecoSpec
