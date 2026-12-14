import DecoSpec.CeilingRounding

/-! The CNS table limit is nonincreasing, under binary64 rounding.

Within one segment of the NOAA table, `cns_limit_minutes` in `src/oxygen.rs`
interpolates between the nodes `(p₀, m₀)` and `(p₁, m₁)`:

```text
span = p₁ - p₀
t    = (p - p₀) / span
m₀ + (m₁ - m₀) * t
```

with every operation rounded. Each step is monotone under nearest rounding
(`rnd_monotone`): the span is positive and the table falls (`m₁ ≤ m₀`), so the
rounded limit never rises with pressure (`fpCnsInterp_antitone`). Kani proves
every node returns its published limit exactly (`cns_limit_nodes_are_exact`),
so the segments compose by transitivity: the limit is nonincreasing over the
whole table.

The ten per-segment Kani harnesses that check this on the compiled code take
two symbolic divisions and exceed the solver's budget, even for adjacent
pairs, so they remain opt-in experiments. -/
namespace DecoSpec

/-- Rounding moves a value of magnitude at most `2^20` by at most one. -/
private theorem rnd_rel_error_like (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (x : ℝ)
    (hx : |x| ≤ 2 ^ 20) : |rnd x - x| ≤ 1 := by
  have hx' : |x| ≤ (2 : ℝ) ^ (20 : ℤ) := by
    rw [show ((2 : ℝ) ^ (20 : ℤ)) = 2 ^ 20 by norm_num]; exact hx
  have h := binary64_pow2_error x (rnd x) 20 (by norm_num) (by norm_num) hx'
    (hr x (hx.trans (by norm_num)))
  have : (2 : ℝ) ^ ((20 : ℤ) - 54) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  linarith

/-- One table segment's interpolation as Rust computes it. -/
noncomputable def fpCnsInterp (rnd : ℝ → ℝ) (p₀ m₀ p₁ m₁ p : ℝ) : ℝ :=
  rnd (m₀ + rnd (rnd (m₁ - m₀) * rnd (rnd (p - p₀) / rnd (p₁ - p₀))))

/-- Within a segment, a higher pressure never gives a longer limit. -/
theorem fpCnsInterp_antitone (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (p₀ m₀ p₁ m₁ p q : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 2) (hspan : 1 / 20 ≤ p₁ - p₀)
    (hm₁ : 0 ≤ m₁) (hm₀ : m₀ ≤ 1000) (hfall : m₁ ≤ m₀)
    (hp : p₀ ≤ p) (hpq : p ≤ q) (hq : q ≤ p₁) :
    fpCnsInterp rnd p₀ m₀ p₁ m₁ q ≤ fpCnsInterp rnd p₀ m₀ p₁ m₁ p := by
  have hb : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr hb hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans hb
  have mono := fun x y (hx : |x| ≤ 2 ^ 60) (hy : |y| ≤ 2 ^ 60) (hxy : x ≤ y) =>
    rnd_monotone rnd (2 ^ 60) x y hr hx hy hxy
  have hsmall : (1 : ℝ) / 2 ^ 47 ≤ 1 / 100 := by norm_num
  -- The offsets from the segment start, rounded: in order, and at most 3.
  have hxp := e (p - p₀) (by rw [abs_le]; constructor <;> linarith)
  have hxq := e (q - p₀) (by rw [abs_le]; constructor <;> linarith)
  have hx : rnd (p - p₀) ≤ rnd (q - p₀) :=
    mono _ _ (hdom _ (by rw [abs_le]; constructor <;> linarith))
      (hdom _ (by rw [abs_le]; constructor <;> linarith)) (by linarith)
  have hxpb := abs_le.mp hxp
  have hxqb := abs_le.mp hxq
  -- The span, rounded: at least `1/32`, a representable value below it.
  have hs : 1 / 32 ≤ rnd (p₁ - p₀) := nearest_ge_of_representable _ _ _
    ⟨1, -5, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by linarith)
    (hr _ (hdom _ (by rw [abs_le]; constructor <;> linarith)))
  have hs0 : 0 < rnd (p₁ - p₀) := by linarith
  set s := rnd (p₁ - p₀)
  -- The fractions, before and after rounding.
  have hyb : ∀ x : ℝ, |x| ≤ 3 → |x / s| ≤ 96 := fun x hx => by
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]; nlinarith [abs_nonneg x]
  have hyp := hyb (rnd (p - p₀)) (by rw [abs_le]; constructor <;> linarith)
  have hyq := hyb (rnd (q - p₀)) (by rw [abs_le]; constructor <;> linarith)
  have ht : rnd (rnd (p - p₀) / s) ≤ rnd (rnd (q - p₀) / s) :=
    mono _ _ (hyp.trans (by norm_num)) (hyq.trans (by norm_num))
      (div_le_div_of_nonneg_right hx hs0.le)
  have htb : ∀ x : ℝ, |x| ≤ 96 → |rnd x| ≤ 97 := fun x hx => by
    have := rnd_rel_error_like rnd hr x (hx.trans (by norm_num))
    linarith [abs_sub_abs_le_abs_sub (rnd x) x]
  -- The slope, rounded: not positive, and at most 1000 in size.
  have hc0 : rnd (m₁ - m₀) ≤ 0 := nearest_le_of_representable _ _ _ binary64Value_zero
    (by linarith) (hr _ (by rw [abs_le]; constructor <;> linarith))
  have hcb : |rnd (m₁ - m₀)| ≤ 1001 := by
    have := rnd_rel_error_like rnd hr (m₁ - m₀) (by rw [abs_le]; constructor <;> linarith)
    have : |m₁ - m₀| ≤ 1000 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_sub_abs_le_abs_sub (rnd (m₁ - m₀)) (m₁ - m₀)]
  set c := rnd (m₁ - m₀)
  set tp := rnd (rnd (p - p₀) / s)
  set tq := rnd (rnd (q - p₀) / s)
  have htp := htb _ hyp
  have htq := htb _ hyq
  -- Multiplying by the nonpositive slope reverses the order.
  have hct : c * tq ≤ c * tp := mul_le_mul_of_nonpos_left ht hc0
  have hprod : ∀ x : ℝ, |x| ≤ 97 → |c * x| ≤ 98000 := fun x hx => by
    rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x]
  have hu : rnd (c * tq) ≤ rnd (c * tp) :=
    mono _ _ ((hprod _ htq).trans (by norm_num)) ((hprod _ htp).trans (by norm_num)) hct
  have hub : ∀ x : ℝ, |x| ≤ 97 → |rnd (c * x)| ≤ 98001 := fun x hx => by
    have := rnd_rel_error_like rnd hr (c * x) ((hprod x hx).trans (by norm_num))
    linarith [abs_sub_abs_le_abs_sub (rnd (c * x)) (c * x), hprod x hx]
  have hsum : ∀ x : ℝ, |x| ≤ 98001 → |m₀ + x| ≤ 2 ^ 60 := fun x hx => by
    have := abs_add_le m₀ x
    have : |m₀| ≤ 1000 := by rw [abs_le]; constructor <;> linarith
    have : (1000 : ℝ) + 98001 ≤ 2 ^ 60 := by norm_num
    linarith
  exact mono _ _ (hsum _ (hub _ htq)) (hsum _ (hub _ htp)) (by linarith)

end DecoSpec
