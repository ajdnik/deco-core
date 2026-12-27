import DecoModel.Verification.Exponential
import DecoModel.Verification.Units
import DecoSpec.FixedOxygenRun

/-!
# The oxygen clocks

One exposure, as `src/oxygen.rs` charges it, steps the CNS clock by
`DecoSpec.cnsStepFx` and the OTU count by `DecoSpec.otuStepFx`, for every
pressure, duration and state.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### Two more kernels -/

theorem quotient_caps (whole part : ℕ) :
    min (min (min (whole : ℤ) (2 ^ 63 - 1) * 2 ^ 40) (2 ^ 63 - 1) + (part : ℤ)) (2 ^ 63 - 1) =
      ((min (min (whole * 2 ^ 40) (2 ^ 63 - 1) + part) (2 ^ 63 - 1) : ℕ) : ℤ) := by
  omega

/-- `quotient` is `DecoSpec.quotientFx`. -/
@[step]
theorem quotient_spec (value divisor : Std.U64) (hd : 0 < divisor.val) :
    deco_core.fixed.quotient value divisor ⦃ r =>
      r.val = DecoSpec.quotientFx value.val divisor.val ⦄ := by
  have hmax : core.num.I64.MAX.val = 2 ^ 63 - 1 := by simp [core.num.I64.MAX, I64.rMax]
  unfold deco_core.fixed.quotient DecoSpec.quotientFx
  step as ⟨o, whole, ho, hwhole⟩
  step as ⟨o', rest, ho', hrest⟩
  subst ho ho'
  simp only
  step as ⟨c, hc⟩
  have hcap : core.result.Result.unwrap_or c core.num.I64.MAX ⦃ r =>
      r.val = min (whole.val : ℤ) (2 ^ 63 - 1) ⦄ := by
    rcases hc with ⟨hsmall, v, hv, hv'⟩ | ⟨hbig, hv⟩ <;> subst hv <;>
      simp only [core.result.Result.unwrap_or, WP.spec_ok] <;> omega
  step with hcap as ⟨whole1, hwhole1⟩
  step with share_spec as ⟨s, hs⟩
  step as ⟨q, hq⟩
  have hs64 : s.val < 2 ^ 64 := by scalar_tac
  replace hq : q.val = s.val / 2 ^ 24 := by rw [hq, Nat.shiftRight_eq_div_pow]
  have hpart : (UScalar.hcast .I64 q : Std.I64).val = q.val := by
    rw [UScalar.hcast_val_eq]; exact bmod_small _ (by omega)
  step as ⟨part, hpart'⟩
  rw [← hpart'] at hpart
  step as ⟨one, hone⟩
  replace hone : one.val = 2 ^ 40 := by rw [hone, i64_size]; rfl
  step with i64_saturating_mul_top_spec as ⟨m, hm⟩
  step with i64_saturating_add_top_spec as ⟨r, hr⟩
  rw [hr, hm, hpart, hq, hs, hone, hwhole1, hwhole, hrest]
  exact quotient_caps _ _

/-- `mul_shift` by 32, where the product fits 64 bits: rounded to nearest. -/
theorem mul_shift_spec (a b : Std.U64) (h : a.val * b.val < 2 ^ 63) :
    deco_core.fixed.mul_shift a b 32#u32 ⦃ r => r.val = (a.val * b.val + 2 ^ 31) / 2 ^ 32 ⦄ := by
  have h64 : core.num.U64.BITS.val = 64 := by simp [core.num.U64.BITS]
  unfold deco_core.fixed.mul_shift
  have hcontains : core.ops.range.Range.contains core.U32.Insts.CoreCmpPartialOrdU32
      core.U32.Insts.CoreCmpPartialOrdU32 core.U32.Insts.CoreCmpPartialOrdU32
      { start := 1#u32, «end» := core.num.U64.BITS } 32#u32 ⦃ r => r = true ⦄ := by
    unfold core.ops.range.Range.contains core.ops.range.bound_le core.ops.range.bound_lt
    simp [core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd, h64]
    rw [show compare 1 32 = Ordering.lt from rfl, show compare 32 64 = Ordering.lt from rfl]
    simp
  step with hcontains as ⟨b1, hb1⟩
  subst hb1
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step as ⟨high, low, hhigh, hlow⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hlow
  rw [Nat.div_eq_of_lt (by omega)] at hhigh
  step as ⟨i, hi⟩
  have hi0 : ¬ (i != 0#u64) = true := by
    have : i = 0#u64 := by apply UScalar.eq_of_val_eq; rw [hi, hhigh]; simp
    simp [this]
  simp only [hi0, Bool.false_eq_true, ite_false]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨half, hhalf⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨joined, hjoined⟩
  have hj : joined.val = a.val * b.val / 2 ^ 32 := by
    rw [hjoined, UScalar.val_or, hi4, hhigh, hi5, hlow, Nat.shiftRight_eq_div_pow]; simp
  have hh : half.val = a.val * b.val / 2 ^ 31 % 2 := by
    have h1 : (1#u64 : Std.U64).val = 1 := by simp
    rw [hhalf, UScalar.val_and, h1, Nat.and_one_is_mod, hi2, hlow, hi1, Nat.shiftRight_eq_div_pow]
  step as ⟨r, hr⟩
  rw [hr, hj, hh]
  generalize a.val * b.val = q
  omega

/-! ### The CNS table -/

/-- An entry of a table as stored: pressure and limit. -/
def nodeValues (n : ℕ × ℕ) : ℤ × ℤ := (DecoSpec.millibarFx n.1, 60000 * n.2)

def entryValues (e : deco_core.units.Bar × deco_core.units.Minutes) : ℤ × ℤ := (e.1.val, e.2.val)

/-- Between two entries the table is one straight segment. -/
theorem tableFx_between (p : ℤ) : ∀ (rest : List (ℕ × ℕ)) (a : ℕ × ℕ) (k : ℕ) (m n : ℕ × ℕ),
    (∀ j < k, ∀ x, rest[j]? = some x → ¬ p ≤ DecoSpec.millibarFx x.1) →
    (a :: rest)[k]? = some m → rest[k]? = some n → p ≤ DecoSpec.millibarFx n.1 →
    DecoSpec.tableFx a rest p = DecoSpec.cnsInterpFx (DecoSpec.millibarFx m.1) (60000 * m.2)
      (DecoSpec.millibarFx n.1) (60000 * n.2) p := by
  intro rest
  induction rest with
  | nil => intro a k m n _ _ hn; simp at hn
  | cons b rest ih =>
    intro a k m n hprev hm hn hp
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hn
      subst hm hn
      simp only [DecoSpec.tableFx, hp, ite_true]
    | succ k =>
      have hb := hprev 0 (by omega) b (by simp)
      simp only [DecoSpec.tableFx, hb, ite_false]
      simp only [List.getElem?_cons_succ] at hm hn
      exact ih b k m n (fun j hj x hx => hprev (j + 1) (by omega) x (by simpa using hx)) hm hn hp

/-- Past the end the last entry holds. -/
theorem tableFx_past (p : ℤ) : ∀ (rest : List (ℕ × ℕ)) (a m : ℕ × ℕ),
    (∀ (j : ℕ) (x : ℕ × ℕ), rest[j]? = some x → ¬ p ≤ DecoSpec.millibarFx x.1) →
    (a :: rest)[rest.length]? = some m → DecoSpec.tableFx a rest p = 60000 * m.2 := by
  intro rest
  induction rest with
  | nil => intro a m _ hm; simp at hm; subst hm; simp [DecoSpec.tableFx]
  | cons b rest ih =>
    intro a m hall hm
    have hb := hall 0 b (by simp)
    simp only [DecoSpec.tableFx, hb, ite_false]
    exact ih b m (fun j x hx => hall (j + 1) x (by simpa using hx)) (by simpa using hm)

@[step]
theorem minutes_add_spec (x y : deco_core.units.Minutes) (h1 : -2 ^ 63 ≤ x.val + y.val)
    (h2 : x.val + y.val < 2 ^ 63) :
    deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add x y ⦃ r =>
      r.val = x.val + y.val ⦄ := by
  unfold deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add
  step*

@[step]
theorem minutes_sub_spec (x y : deco_core.units.Minutes) (h1 : -2 ^ 63 ≤ x.val - y.val)
    (h2 : x.val - y.val < 2 ^ 63) :
    deco_core.units.Minutes.Insts.CoreOpsArithSubMinutesMinutes.sub x y ⦃ r =>
      r.val = x.val - y.val ⦄ := by
  unfold deco_core.units.Minutes.Insts.CoreOpsArithSubMinutesMinutes.sub
  step*

/-- `between_entries` is `DecoSpec.cnsInterpFx`, for a limit that does not rise. -/
@[step]
theorem between_entries_spec (previous next : deco_core.units.Bar × deco_core.units.Minutes)
    (p : deco_core.units.Bar) (h1 : 0 ≤ previous.1.val) (h2 : previous.1.val ≤ p.val)
    (h3 : 0 ≤ next.1.val) (h4 : 0 ≤ next.2.val) (h5 : next.2.val ≤ previous.2.val) :
    deco_core.oxygen.between_entries previous next p ⦃ r => r.val = DecoSpec.cnsInterpFx
      previous.1.val previous.2.val next.1.val next.2.val p.val ⦄ := by
  obtain ⟨p0, m0⟩ := previous
  obtain ⟨p1, m1⟩ := next
  simp only at h1 h2 h3 h4 h5 ⊢
  have hp : p.val < 2 ^ 63 := by scalar_tac
  have hp0 : p0.val < 2 ^ 63 := by scalar_tac
  have hp1 : p1.val < 2 ^ 63 := by scalar_tac
  have hm0 : m0.val < 2 ^ 63 := by scalar_tac
  unfold deco_core.oxygen.between_entries DecoSpec.cnsInterpFx
  step as ⟨d, hd⟩
  step as ⟨into, hinto⟩
  step as ⟨w, hw⟩
  step as ⟨whole, hwhole⟩
  step with share_spec as ⟨along, halong⟩
  step as ⟨fall, hfall⟩
  step as ⟨move, hmove⟩
  have hrange := (DecoSpec.scaleFx_range fall.val along.val (by scalar_tac)).2 (by omega)
  rw [← hmove] at hrange
  step as ⟨r, hr⟩
  step as ⟨c, hc⟩
  have hc' : c = true := by rw [hc]; simp; omega
  subst hc'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step as ⟨c, hc⟩
  have hc' : c = true := by rw [hc]; simp; omega
  subst hc'
  simp only [ite_true]
  refine spec_ok_bind ?_
  simp only [WP.spec_ok]
  rw [hr, hmove, hfall, halong, hinto, hwhole, hd, hw]

/-- `first_at_or_above`: the first entry the pressure does not pass, or the
length where it passes them all. -/
@[step]
theorem first_at_or_above_spec (table : Slice (deco_core.units.Bar × deco_core.units.Minutes))
    (p : deco_core.units.Bar) :
    deco_core.oxygen.first_at_or_above table p ⦃ r => r.val ≤ table.val.length ∧
      (∀ j < r.val, ∀ e, table.val[j]? = some e → ¬ p.val ≤ e.1.val) ∧
      (∀ e, table.val[r.val]? = some e → p.val ≤ e.1.val) ⦄ := by
  unfold deco_core.oxygen.first_at_or_above core.slice.Slice.len
    rust_primitives.slice.slice_length
  refine spec_ok_bind ?_
  have hl : (Slice.len table).val = table.val.length := by simp
  generalize Slice.len table = len at hl ⊢
  unfold deco_core.oxygen.first_at_or_above_loop
  apply loop.spec_decr_nat (fun x => len.val - x.start.val)
    (fun x => x.end = len ∧ x.start.val ≤ len.val ∧
      ∀ j < x.start.val, ∀ e, table.val[j]? = some e → ¬ p.val ≤ e.1.val)
  · rintro ⟨s, e⟩ ⟨he, hle, hall⟩
    simp only at he hle hall ⊢
    subst he
    unfold deco_core.oxygen.first_at_or_above_loop.body
    step with range_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      simp only [WP.spec_ok]
      have : s.val = e.val := by omega
      refine ⟨by omega, by rw [← this]; exact hall, ?_⟩
      intro x hx
      rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
    · subst ho hit
      simp only
      step with slice_get_spec as ⟨o1, ho1⟩
      rw [List.getElem?_eq_getElem (by omega)] at ho1
      subst ho1
      have hget : table.val[s.val]? = some (table.val[s.val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      generalize table.val[s.val]'(by omega) = entry at hget ⊢
      obtain ⟨eb, em⟩ := entry
      simp only [core.option.Option.is_some_and,
        deco_core.oxygen.first_at_or_above.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PairBarMinutesBool.call_once]
      step as ⟨b, hb⟩
      by_cases hp : p.val ≤ eb.val
      · simp only [hp, decide_true] at hb
        simp only [hb, ite_true, WP.spec_ok]
        refine ⟨by omega, hall, ?_⟩
        intro x hx
        rw [hget, Option.some.injEq] at hx
        rw [← hx]; exact hp
      · simp only [hp, decide_false] at hb
        simp only [hb, Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨trivial, by omega, ?_, by omega⟩
        intro j hj x hx
        rcases Nat.lt_or_ge j s.val with h | h
        · exact hall j h x hx
        · have : j = s.val := by omega
          subst this
          rw [hget, Option.some.injEq] at hx
          rw [← hx]; exact hp
  · exact ⟨rfl, by simp, by simp⟩

theorem millibarFx_nonneg (mb : ℕ) : 0 ≤ DecoSpec.millibarFx mb := by
  unfold DecoSpec.millibarFx; positivity

theorem floor_spec : deco_core.oxygen.CNS_FLOOR ⦃ r => r.val = DecoSpec.oxygenFloorFx ⦄ := by
  unfold deco_core.oxygen.CNS_FLOOR deco_core.units.Bar.from_millibar
  step with binary_spec as ⟨r, hr⟩
  rw [hr]; decide

/-- `interpolate` over a table of falling limits is `DecoSpec.limitFx`, from half
a bar on. -/
theorem interpolate_spec (nodes : List (ℕ × ℕ)) (hne : nodes ≠ [])
    (hfall : nodes.Pairwise (fun m n => n.2 ≤ m.2))
    (table : Slice (deco_core.units.Bar × deco_core.units.Minutes))
    (htable : table.val.map entryValues = nodes.map nodeValues) (p : deco_core.units.Bar)
    (hp : DecoSpec.oxygenFloorFx ≤ p.val) :
    deco_core.oxygen.interpolate table p ⦃ r =>
      ∃ v, r = some v ∧ v.val = DecoSpec.limitFx nodes p.val ⦄ := by
  have hlen : table.val.length = nodes.length := by
    have := congrArg List.length htable; simpa using this
  -- Entry `i` of the stored table is node `i`.
  have hnode : ∀ (i : ℕ) e, table.val[i]? = some e →
      ∃ n, nodes[i]? = some n ∧ e.1.val = DecoSpec.millibarFx n.1 ∧ e.2.val = 60000 * n.2 := by
    intro i e he
    have h := congrArg (·[i]?) htable
    simp only [List.getElem?_map, he, Option.map_some] at h
    cases hn : nodes[i]? with
    | none => rw [hn] at h; simp at h
    | some n =>
      rw [hn] at h
      simp only [Option.map_some, Option.some.injEq, entryValues, nodeValues, Prod.mk.injEq] at h
      exact ⟨n, rfl, h.1, h.2⟩
  obtain ⟨a, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  subst hcons
  have hlen0 : 0 < table.val.length := by rw [hlen]; simp
  unfold deco_core.oxygen.interpolate
  step with floor_spec as ⟨f, hf⟩
  step as ⟨b, hb⟩
  have hb' : b = false := by rw [hb, hf]; simp; omega
  simp only [hb', Bool.false_eq_true, ite_false]
  step with slice_first_spec as ⟨o, ho⟩
  rw [List.getElem?_eq_getElem hlen0] at ho
  obtain ⟨na, hna, ha1, ha2⟩ := hnode 0 _ (List.getElem?_eq_getElem hlen0)
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hna
  subst hna
  subst ho
  generalize table.val[0] = first at ha1 ha2 ⊢
  obtain ⟨fb, fm⟩ := first
  simp only at ha1 ha2
  simp only [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  refine spec_ok_bind ?_
  simp only
  step as ⟨c, hc⟩
  unfold DecoSpec.limitFx
  rw [ha1] at hc
  by_cases hfirst : p.val ≤ DecoSpec.millibarFx a.1
  · simp only [hfirst, decide_true] at hc
    simp only [hc, hfirst, ite_true, WP.spec_ok]
    exact ⟨_, rfl, ha2⟩
  simp only [hfirst, decide_false] at hc
  simp only [hc, hfirst, Bool.false_eq_true, ite_false]
  step as ⟨index, hle, hbelow, hat⟩
  -- The first entry is passed, so the index is at least one.
  have hidx : 0 < index.val := by
    by_contra h0
    have h0 : index.val = 0 := by omega
    obtain ⟨e, he⟩ : ∃ e, table.val[0]? = some e := ⟨_, List.getElem?_eq_getElem hlen0⟩
    obtain ⟨n, hn, hn1, -⟩ := hnode 0 e he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
    subst hn
    have := hat e (by rw [h0]; exact he)
    omega
  step as ⟨i, hi⟩
  step with slice_get_spec as ⟨o1, ho1⟩
  have hilt : i.val < table.val.length := by omega
  rw [List.getElem?_eq_getElem hilt] at ho1
  obtain ⟨m, hm, hm1, hm2⟩ := hnode i.val _ (List.getElem?_eq_getElem hilt)
  have hpassed := hbelow i.val (by omega) _ (List.getElem?_eq_getElem hilt)
  subst ho1
  generalize table.val[i.val] = previous at hm1 hm2 hpassed ⊢
  refine spec_ok_bind ?_
  simp only
  have hprev : ∀ j < i.val, ∀ x, rest[j]? = some x → ¬ p.val ≤ DecoSpec.millibarFx x.1 := by
    intro j hj x hx
    have hjl : j + 1 < table.val.length := by omega
    obtain ⟨n, hn, hn1, -⟩ := hnode (j + 1) _ (List.getElem?_eq_getElem hjl)
    simp only [List.getElem?_cons_succ, hx, Option.some.injEq] at hn
    subst hn
    rw [← hn1]
    exact hbelow (j + 1) (by omega) _ (List.getElem?_eq_getElem hjl)
  step with slice_get_spec as ⟨o2, ho2⟩
  by_cases hend : index.val < table.val.length
  · rw [List.getElem?_eq_getElem hend] at ho2
    obtain ⟨n, hn, hn1, hn2⟩ := hnode index.val _ (List.getElem?_eq_getElem hend)
    have hpn := hat _ (List.getElem?_eq_getElem hend)
    subst ho2
    generalize table.val[index.val] = next at hn1 hn2 hpn ⊢
    have hstep : index.val = i.val + 1 := by omega
    have hnm : n.2 ≤ m.2 := by
      obtain ⟨g1, g1'⟩ := List.getElem?_eq_some_iff.mp hm
      obtain ⟨g2, g2'⟩ := List.getElem?_eq_some_iff.mp hn
      rw [← g1', ← g2']
      exact List.pairwise_iff_getElem.mp hfall _ _ g1 g2 (by omega)
    have := millibarFx_nonneg m.1
    have := millibarFx_nonneg n.1
    simp only
    step with between_entries_spec previous next p (by omega) (by omega) (by omega) (by omega)
      (by omega) as ⟨r, hr⟩
    rw [hstep] at hn
    simp only [List.getElem?_cons_succ] at hn
    refine ⟨_, rfl, ?_⟩
    rw [hr, hm1, hm2, hn1, hn2]
    exact (tableFx_between p.val rest a i.val m n hprev hm hn (by omega)).symm
  · rw [List.getElem?_eq_none (by omega)] at ho2
    subst ho2
    obtain ⟨pb, pm⟩ := previous
    refine WP.spec_ok _ |>.mpr ⟨_, rfl, ?_⟩
    have hl : i.val = rest.length := by simp at hlen; omega
    rw [hm2]
    refine (tableFx_past p.val rest a m ?_ (by rw [← hl]; exact hm)).symm
    intro j x hx
    obtain ⟨g, -⟩ := List.getElem?_eq_some_iff.mp hx
    have hjl : j + 1 < table.val.length := by simp at hlen; omega
    obtain ⟨n, hn, hn1, -⟩ := hnode (j + 1) _ (List.getElem?_eq_getElem hjl)
    simp only [List.getElem?_cons_succ, hx, Option.some.injEq] at hn
    subst hn
    rw [← hn1]
    exact hbelow (j + 1) (by omega) _ (List.getElem?_eq_getElem hjl)

/-! ### The OTU dose -/

/-- The OTU rate stays far under the bound `otu_dose` asserts, whatever the
pressure. -/
theorem otuRateFx_lt (e : ℕ) (h0 : 0 < e) (h : e < 2 ^ 63) : DecoSpec.otuRateFx e < 2 ^ 56 := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heR : (0 : ℝ) < e := by exact_mod_cast h0
  have hlog : Real.log ((e : ℝ) / 2 ^ 32) / Real.log 2 ≤ 31 := by
    rw [div_le_iff₀ hL0, show (31 : ℝ) * Real.log 2 = Real.log (2 ^ 31) by
      rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : ((e : ℕ) : ℝ) ≤ ((2 ^ 63 : ℕ) : ℝ) := Nat.cast_le.mpr h.le
    push_cast at this
    linarith [show (2 : ℝ) ^ 31 * 2 ^ 32 = 2 ^ 63 by norm_num]
  have herr := (abs_le.mp (DecoSpec.log2Fx_error e h0 (by omega))).2
  have hw : (DecoSpec.log2Fx e : ℝ) - 7 * 2 ^ 56 ≤ 24 * 2 ^ 56 + 2 := by
    have : (DecoSpec.log2Fx e : ℝ) / 2 ^ 56 ≤ 31 + 17 / 2 ^ 60 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    norm_num at this ⊢
    linarith
  unfold DecoSpec.otuRateFx
  set w := DecoSpec.log2Fx e - 7 * 2 ^ 56 with hwdef
  have hwR : (w : ℝ) ≤ 24 * 2 ^ 56 + 2 := by rw [hwdef]; push_cast; norm_num at hw ⊢; linarith
  have hc : DecoSpec.otuExponentFx < 2 ^ 64 := by unfold DecoSpec.otuExponentFx; norm_num
  have hs : DecoSpec.scaleFx w DecoSpec.otuExponentFx ≤ 20 * 2 ^ 56 := by
    rcases le_total w 0 with hw0 | hw0
    · have := ((DecoSpec.scaleFx_range w _ hc).2 hw0).2; omega
    · have h1 := (abs_le.mp (DecoSpec.scaleFx_error w DecoSpec.otuExponentFx)).2
      have h2 := (abs_le.mp DecoSpec.otuExponentFx_error).2
      have hw0R : (0 : ℝ) ≤ w := by exact_mod_cast hw0
      have h3 : (w : ℝ) * ((DecoSpec.otuExponentFx : ℝ) / 2 ^ 64) ≤ (24 * 2 ^ 56 + 2) * (831 / 1000) :=
        mul_le_mul hwR (by norm_num at h2 ⊢; linarith) (by positivity) (by positivity)
      have : (DecoSpec.scaleFx w DecoSpec.otuExponentFx : ℝ) ≤ ((20 * 2 ^ 56 : ℤ) : ℝ) := by
        push_cast; norm_num at h1 h3 ⊢; linarith
      exact_mod_cast this
  generalize DecoSpec.scaleFx w DecoSpec.otuExponentFx = s at hs
  have h1 := (abs_le.mp (DecoSpec.exp2Fx_error s (by omega))).2
  have hsR : (s : ℝ) / 2 ^ 56 ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hs
  have h2 : Real.exp ((s : ℝ) / 2 ^ 56 * Real.log 2) ≤ 2 ^ 20 := by
    calc _ ≤ Real.exp (20 * Real.log 2) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsR hL0.le)
      _ = 2 ^ 20 := by
        rw [show (20 : ℝ) * Real.log 2 = Real.log (2 ^ 20) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
  have h3 : (DecoSpec.exp2Fx s : ℝ) < ((2 ^ 56 : ℕ) : ℝ) := by
    have h4 : (DecoSpec.exp2Fx s : ℝ) / 2 ^ 32 ≤ 2 ^ 20 + 2 := by
      have : Real.exp ((s : ℝ) / 2 ^ 56 * Real.log 2) / 2 ^ 60 ≤ 2 ^ 20 / 2 ^ 60 := by gcongr
      norm_num at this h1 h2 ⊢
      linarith
    rw [div_le_iff₀ (by positivity)] at h4
    push_cast; norm_num at h4 ⊢; linarith
  exact Nat.cast_lt.mp h3

/-- `2^x` for `x` of at most zero is at most one. -/
theorem exp2Fx_le_one (s : ℤ) (h : s ≤ 0) : DecoSpec.exp2Fx s ≤ 2 ^ 32 := by
  have h1 := (abs_le.mp (DecoSpec.exp2Fx_error s (by omega))).2
  have hsR : (s : ℝ) ≤ 0 := by exact_mod_cast h
  have h2 : Real.exp ((s : ℝ) / 2 ^ 56 * Real.log 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hsR (by positivity))
      (Real.log_pos (by norm_num)).le)
  have h3 : (DecoSpec.exp2Fx s : ℝ) < ((2 ^ 32 + 1 : ℕ) : ℝ) := by
    have h4 : (DecoSpec.exp2Fx s : ℝ) / 2 ^ 32 ≤ 1 + 1 / 2 ^ 33 + 1 / 2 ^ 60 := by
      have : Real.exp ((s : ℝ) / 2 ^ 56 * Real.log 2) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by gcongr
      linarith
    rw [div_le_iff₀ (by positivity)] at h4
    norm_num at h4; push_cast; linarith
  have := Nat.cast_lt.mp h3
  omega

/-- `otu_dose` is `DecoSpec.otuDoseFx`, for any pressure over the floor. -/
@[step]
theorem otu_dose_spec (excess : deco_core.units.Bar) (t : deco_core.units.Minutes)
    (h : 0 < excess.val) :
    deco_core.oxygen.otu_dose excess t ⦃ r =>
      r.val = DecoSpec.otuDoseFx excess.val.toNat t.val.toNat ⦄ := by
  have hx : excess.val < 2 ^ 63 := by scalar_tac
  have hcon : deco_core.fixed_tables.OTU_EXPONENT.val = DecoSpec.otuExponentFx := by
    simp [deco_core.fixed_tables.OTU_EXPONENT, DecoSpec.otuExponentFx]
  have hmax : core.num.I64.MAX.val = 2 ^ 63 - 1 := by simp [core.num.I64.MAX, I64.rMax]
  have h0 : (0#i64 : Std.I64).val = 0 := by simp
  unfold deco_core.oxygen.otu_dose
  step as ⟨m, hm⟩
  step as ⟨e, he⟩
  replace he : e.val = excess.val.toNat := by omega
  step as ⟨o, ho⟩
  rcases ho with ⟨hz, -⟩ | ⟨hpos, log, ho, hlog⟩
  · omega
  subst ho
  simp only
  have hlogb : -2 ^ 62 ≤ log.val := by
    rw [hlog]
    have h1 := (abs_le.mp (DecoSpec.log2Fx_error e.val hpos (by scalar_tac))).1
    have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : (-32 : ℝ) ≤ Real.log ((e.val : ℝ) / 2 ^ 32) / Real.log 2 := by
      rw [le_div_iff₀ hL0, show (-32 : ℝ) * Real.log 2 = Real.log ((2 ^ 32)⁻¹) by
        rw [Real.log_inv, Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity)
      rw [inv_eq_one_div]
      have : (1 : ℝ) ≤ e.val := by exact_mod_cast hpos
      gcongr
    have h3 : (-33 : ℝ) ≤ (DecoSpec.log2Fx e.val : ℝ) / 2 ^ 56 := by
      norm_num at h1 ⊢; linarith
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : ((-33 * 2 ^ 56 : ℤ) : ℝ) ≤ (DecoSpec.log2Fx e.val : ℝ) := by
      push_cast; norm_num at h3 ⊢; linarith
    have := Int.cast_le.mp h4
    omega
  step as ⟨seven, hseven⟩
  replace hseven : seven.val = 7 * 2 ^ 56 := by rw [hseven, i64_size]; rfl
  step as ⟨w, hw⟩
  step as ⟨s, hs⟩
  step as ⟨rate, hrate⟩
  have hrate' : rate.val = DecoSpec.otuRateFx e.val := by
    rw [hrate, hs, hw, hseven, hlog, hcon]; rfl
  have hlt := otuRateFx_lt e.val hpos (by omega)
  rw [← hrate'] at hlt
  step as ⟨cap, hcap⟩
  replace hcap : cap.val = 2 ^ 56 := by rw [hcap, u64_size]; rfl
  have hr : rate < cap := by rw [UScalar.lt_equiv, hcap]; exact hlt
  simp only [hr, massert, ite_true]
  refine spec_ok_bind ?_
  step as ⟨ms, hms⟩
  step as ⟨k, hk⟩
  replace hk : k.val = 2 ^ 8 := by rw [hk, u64_size]; rfl
  step as ⟨x, hx'⟩
  step as ⟨high, low, hhigh, hlow⟩
  step with divide_wide_spec as ⟨dose, hdose⟩
  have hwords : high.val * 2 ^ 64 + low.val = ms.val * x.val := by
    rw [hhigh, hlow]; exact Nat.div_add_mod' _ _
  rw [hwords, hx', hk, hms, hrate', he] at hdose
  unfold DecoSpec.otuDoseFx
  step as ⟨c, hc⟩
  have hres : core.result.Result.unwrap_or c core.num.I64.MAX ⦃ r =>
      r.val = ((min dose.val (2 ^ 63 - 1) : ℕ) : ℤ) ⦄ := by
    rcases hc with ⟨hsmall, v, hv, hv'⟩ | ⟨hbig, hv⟩ <;> subst hv <;>
      simp only [core.result.Result.unwrap_or, WP.spec_ok] <;> omega
  step with hres as ⟨r, hr⟩
  rw [hr, hdose]

/-! ### The clocks -/

/-- The CNS table is the one in `DecoSpec`. -/
theorem cns_limits_spec : deco_core.oxygen.CNS_LIMITS ⦃ r =>
    r.val.map entryValues = DecoSpec.cnsNodes.map nodeValues ⦄ := by
  have hnode : ∀ (mb m : Std.I64) (x y : ℕ), mb.val = x → m.val = y → x ≤ 2000 → y ≤ 1000 →
      deco_core.oxygen.node mb m ⦃ e => entryValues e = nodeValues (x, y) ⦄ := by
    intro mb m x y hx hy hx' hy'
    unfold deco_core.oxygen.node deco_core.units.Bar.from_millibar deco_core.units.Minutes.new
    have h1 : (1000#u32 : Std.U32).val = 1000 := by simp
    have h2 : (60000#i64 : Std.I64).val = 60000 := by simp
    step with binary_spec as ⟨b, hb⟩
    step as ⟨s, hs⟩
    simp only [entryValues, nodeValues, Prod.mk.injEq]
    constructor
    · rw [hb, hx]; unfold DecoSpec.millibarFx; push_cast; norm_num
    · rw [hs, hy]; ring
  unfold deco_core.oxygen.CNS_LIMITS
  step with hnode 600#i64 720#i64 600 720 as ⟨p0, h0⟩
  step with hnode 700#i64 570#i64 700 570 as ⟨p1, h1⟩
  step with hnode 800#i64 450#i64 800 450 as ⟨p2, h2⟩
  step with hnode 900#i64 360#i64 900 360 as ⟨p3, h3⟩
  step with hnode 1000#i64 300#i64 1000 300 as ⟨p4, h4⟩
  step with hnode 1100#i64 240#i64 1100 240 as ⟨p5, h5⟩
  step with hnode 1200#i64 210#i64 1200 210 as ⟨p6, h6⟩
  step with hnode 1300#i64 180#i64 1300 180 as ⟨p7, h7⟩
  step with hnode 1400#i64 150#i64 1400 150 as ⟨p8, h8⟩
  step with hnode 1500#i64 120#i64 1500 120 as ⟨p9, h9⟩
  step with hnode 1600#i64 45#i64 1600 45 as ⟨p10, h10⟩
  change List.map entryValues [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] = _
  simp only [List.map_cons, List.map_nil, DecoSpec.cnsNodes, h0, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10]

/-- `cns_limit_minutes` is `DecoSpec.limitFx` of the CNS table. -/
@[step]
theorem cns_limit_minutes_spec (p : deco_core.units.Bar) (hp : DecoSpec.oxygenFloorFx ≤ p.val) :
    deco_core.oxygen.cns_limit_minutes p ⦃ r =>
      ∃ v, r = some v ∧ v.val = DecoSpec.limitFx DecoSpec.cnsNodes p.val ⦄ := by
  unfold deco_core.oxygen.cns_limit_minutes core.array.Array.as_slice
    rust_primitives.slice.array_as_slice
  step with cns_limits_spec as ⟨a, ha⟩
  exact interpolate_spec DecoSpec.cnsNodes (by simp [DecoSpec.cnsNodes])
    (by simp [DecoSpec.cnsNodes]) _ (by simpa using ha) p hp

/-- `cns_clock_limit_minutes` is `DecoSpec.cnsClockLimitFx`, for every pressure
from half a bar on. -/
@[step]
theorem cns_clock_limit_spec (p : deco_core.units.Bar) (hp : DecoSpec.oxygenFloorFx ≤ p.val) :
    deco_core.oxygen.cns_clock_limit_minutes p ⦃ r =>
      ∃ v, r = some v ∧ v.val = DecoSpec.cnsClockLimitFx p.val ⦄ := by
  have hpmax : p.val < 2 ^ 63 := by scalar_tac
  have hend : DecoSpec.tableEndFx = 1759218604442 := by decide
  have hfall : deco_core.fixed_tables.CNS_FALL_FRACTION.val = DecoSpec.cnsFallFx := by
    simp [deco_core.fixed_tables.CNS_FALL_FRACTION, DecoSpec.cnsFallFx]
  unfold deco_core.oxygen.cns_clock_limit_minutes DecoSpec.cnsClockLimitFx
  step as ⟨o, v, ho, hv⟩
  subst ho
  simp only [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  refine spec_ok_bind ?_
  simp only
  step with cns_limits_spec as ⟨a, ha⟩
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice]
  refine spec_ok_bind ?_
  have hsl : (Array.to_slice a).val = a.val := by simp
  have hl : a.val.length = 11 := by simp
  step with slice_last_spec as ⟨o1, ho1⟩
  have hlast : ∃ e : deco_core.units.Bar × deco_core.units.Minutes, o1 = some e ∧
      e.1.val = DecoSpec.tableEndFx ∧ e.2.val = 2700000 := by
    have h := congrArg (·[10]?) ha
    simp only [List.getElem?_map] at h
    rw [hsl, hl] at ho1
    simp only [Nat.reduceSub] at ho1
    rw [← ho1] at h
    rw [List.getElem?_eq_getElem (by omega)] at ho1
    subst ho1
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map_some, DecoSpec.cnsNodes, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, entryValues, nodeValues, Prod.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]; norm_num⟩
  obtain ⟨⟨lp, lm⟩, ho1', hlp, hlm⟩ := hlast
  rw [ho1']
  refine spec_ok_bind ?_
  simp only at hlp hlm ⊢
  step as ⟨b, hb⟩
  rw [hlp] at hb
  by_cases hin : p.val ≤ DecoSpec.tableEndFx
  · simp only [hin, decide_true] at hb
    simp only [hb, hin, ite_true, WP.spec_ok]
    exact ⟨v, rfl, hv⟩
  simp only [hin, decide_false] at hb
  simp only [hb, hin, Bool.false_eq_true, ite_false]
  step as ⟨b1, hb1⟩
  unfold deco_core.units.Bar.from_millibar
  step with binary_spec as ⟨two, htwo⟩
  replace htwo : two.val = 2 * 2 ^ 40 := by rw [htwo]; norm_num
  step as ⟨beyond, hbeyond⟩
  rw [hb1, htwo, hlp] at hbeyond
  have hbnd : 0 ≤ beyond.val ∧ beyond.val ≤ 2 * 2 ^ 40 := by omega
  rw [← hbeyond]
  step as ⟨k, hk⟩
  replace hk : k.val = 2 ^ 16 := by rw [hk, i64_size]; rfl
  step as ⟨steps, hsteps⟩
  rw [hk] at hsteps
  have h14 : (14#i64 : Std.I64).val = 14 := by simp
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hrange := (DecoSpec.scaleFx_range steps.val deco_core.fixed_tables.CNS_FALL_FRACTION.val
    (by scalar_tac)).1 (by omega)
  rw [← hi2] at hrange
  step as ⟨halvings, hhalvings⟩
  unfold core.num.I64.saturating_neg
  have h0 : (0#i64 : Std.I64).val = 0 := by simp
  step as ⟨neg, hneg⟩
  step as ⟨left, hleft⟩
  have hone := exp2Fx_le_one neg.val (by omega)
  rw [← hleft] at hone
  step as ⟨ms, hms⟩
  rw [hlm] at hms
  replace hms : ms.val = 2700000 := by rw [hms]; rfl
  step with mul_shift_spec as ⟨millis, hmillis⟩
  rw [hms] at hmillis
  have hmle : millis.val ≤ 2700000 := by omega
  have hcont : (millis.val : ℤ) = DecoSpec.continuationFx beyond.val := by
    unfold DecoSpec.continuationFx
    simp only
    rw [hmillis, hleft, hneg, hhalvings, hi1, hi2, hsteps, hfall, zero_sub]
  step as ⟨c, hc⟩
  have hres : core.result.Result.unwrap_or c 0#i64 ⦃ r => r.val = (millis.val : ℤ) ⦄ := by
    rcases hc with ⟨hsmall, v, hv, hv'⟩ | ⟨hbig, hv⟩
    · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok]; omega
    · omega
  step with hres as ⟨lim, hlim⟩
  step as ⟨g, hg⟩
  have hg' : g = true := by rw [hg]; simp; omega
  subst hg'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  unfold deco_core.oxygen.CNS_SHORTEST_LIMIT deco_core.units.Minutes.from_secs
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  refine ⟨_, rfl, ?_⟩
  rw [hr, hlim, hcont, hm, one_mul]

theorem floor_value : DecoSpec.oxygenFloorFx = 549755813888 := by decide

@[step]
theorem scalar_add_spec (x y : deco_core.units.Scalar) (h : 0 ≤ y.val) :
    deco_core.units.Scalar.Insts.CoreOpsArithAddAssignScalar.add_assign x y ⦃ r =>
      r.val = DecoSpec.satAdd x.val y.val ⦄ := by
  unfold deco_core.units.Scalar.Insts.CoreOpsArithAddAssignScalar.add_assign
    deco_core.units.Scalar.Insts.CoreOpsArithAddScalarScalar.add DecoSpec.satAdd
  step with i64_saturating_add_top_spec as ⟨r, hr⟩
  exact hr

/-- `accumulate_unchecked` charges both clocks as `DecoSpec` does, and nothing at
or below half a bar. No input is excluded. -/
@[step]
theorem accumulate_unchecked_spec (clocks : deco_core.oxygen.OxygenExposure)
    (p : deco_core.units.Bar) (t : deco_core.units.Minutes) :
    deco_core.oxygen.OxygenExposure.accumulate_unchecked clocks p t ⦃ r =>
      r.cns_fraction.val = (if p.val ≤ DecoSpec.oxygenFloorFx then clocks.cns_fraction.val
        else DecoSpec.cnsStepFx p.val t.val.toNat clocks.cns_fraction.val) ∧
      r.otu.val = DecoSpec.otuStepFx p.val t.val.toNat clocks.otu.val ⦄ := by
  have hpmax : p.val < 2 ^ 63 := by scalar_tac
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  have hsz : deco_core.units.Scalar.ZERO.val = 0 := by simp [deco_core.units.Scalar.ZERO]
  have hfl := floor_value
  unfold deco_core.oxygen.OxygenExposure.accumulate_unchecked
  step as ⟨b, hb⟩
  rw [hz] at hb
  by_cases ht : t.val ≤ 0
  · simp only [ht, decide_true] at hb
    simp only [hb, ite_true, WP.spec_ok]
    have ht0 : t.val.toNat = 0 := by omega
    constructor
    · split_ifs with h
      · rfl
      · simp [DecoSpec.cnsStepFx, h, ht0]
    · simp [DecoSpec.otuStepFx, ht0]
  have ht0 : ¬ t.val.toNat = 0 := by omega
  simp only [ht, decide_false] at hb
  simp only [hb, Bool.false_eq_true, ite_false]
  step with floor_spec as ⟨f, hf⟩
  step as ⟨b2, hb2⟩
  rw [hf] at hb2
  by_cases hp : p.val ≤ DecoSpec.oxygenFloorFx
  · simp only [hp, decide_true] at hb2
    simp only [hb2, hp, ite_true, WP.spec_ok]
    exact ⟨trivial, by simp [DecoSpec.otuStepFx, hp]⟩
  simp only [hp, decide_false] at hb2
  simp only [hb2, hp, Bool.false_eq_true, ite_false]
  step as ⟨o, limit, ho, hlimit⟩
  subst ho
  simp only
  have hlow := (DecoSpec.cnsClockLimitFx_range p.val).1
  step as ⟨ms, hms⟩
  step as ⟨lim, hlim⟩
  step as ⟨q, hq⟩
  step as ⟨cns, hcns⟩
  step as ⟨excess, hexcess⟩
  step as ⟨dose, hdose⟩
  step as ⟨g, hg⟩
  have hg' : g = true := by rw [hg, hsz]; simp; omega
  subst hg'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step as ⟨otu, hotu⟩
  constructor
  · unfold DecoSpec.cnsStepFx
    rw [ite_eq_right hp, ite_eq_right ht0, hcns, hq, hms, hlim, hlimit]
  · unfold DecoSpec.otuStepFx
    rw [ite_eq_right (by tauto), hotu, hdose, hexcess, hf]

@[step]
theorem decay_cns_spec (clocks : deco_core.oxygen.OxygenExposure) (t : deco_core.units.Minutes) :
    deco_core.oxygen.OxygenExposure.decay_cns_unchecked clocks t ⦃ r =>
      r.cns_fraction.val = DecoSpec.cnsRecoveryFx clocks.cns_fraction.val t.val.toNat ∧
        r.otu = clocks.otu ⦄ := by
  have hc : -2 ^ 63 ≤ clocks.cns_fraction.val ∧ clocks.cns_fraction.val < 2 ^ 63 := by
    constructor <;> scalar_tac
  unfold deco_core.oxygen.OxygenExposure.decay_cns_unchecked
    deco_core.oxygen.OxygenExposure.decay_cns_unchecked.CLOCK DecoSpec.cnsRecoveryFx
    deco_core.units.Scalar.Insts.CoreOpsArithSubAssignScalar.sub_assign
    deco_core.units.Scalar.Insts.CoreOpsArithSubScalarScalar.sub
  step as ⟨ms, hms⟩
  have h90 : deco_core.oxygen.CNS_HALF_TIME = ok 5400000#i64 := by
    unfold deco_core.oxygen.CNS_HALF_TIME deco_core.units.Minutes.new
    have h : (90#i64 : Std.I64).val * (60000#i64 : Std.I64).val = 5400000 := rfl
    obtain ⟨i, hi, hv⟩ := WP.spec_imp_exists
      (i64_saturating_mul_spec 90#i64 60000#i64 (by rw [h]; norm_num) (by rw [h]; norm_num))
    rw [hi, bind_ok]
    exact congrArg _ (IScalar.eq_of_val_eq (hv.trans h))
  simp only [h90, deco_core.units.Minutes.as_millis, lift, bind_ok]
  step as ⟨clock, hvalid, hmillis⟩
  have hclock : clock.millis.val = 5400000 := by rw [hmillis]; rfl
  step as ⟨u, hu⟩
  rw [hclock, hms] at hu
  step as ⟨back, hback⟩
  obtain ⟨r1, r2⟩ := DecoSpec.scaleFx_range clocks.cns_fraction.val u.val (by scalar_tac)
  rw [← hback] at r1 r2
  have hfits : -2 ^ 63 ≤ clocks.cns_fraction.val - back.val ∧
      clocks.cns_fraction.val - back.val < 2 ^ 63 := by
    rcases le_total 0 clocks.cns_fraction.val with h | h
    · have := r1 h; omega
    · have := r2 h; omega
  step as ⟨r, hr⟩
  rw [hr, hback, hu]

/-- `expose_unchecked` runs both clocks exactly as `DecoSpec` steps them, for
every pressure, duration and state. -/
@[step]
theorem expose_spec (clocks : deco_core.oxygen.OxygenExposure) (p : deco_core.units.Bar)
    (t : deco_core.units.Minutes) :
    deco_core.oxygen.OxygenExposure.expose_unchecked clocks p t ⦃ r =>
      r.cns_fraction.val = DecoSpec.cnsStepFx p.val t.val.toNat clocks.cns_fraction.val ∧
      r.otu.val = DecoSpec.otuStepFx p.val t.val.toNat clocks.otu.val ⦄ := by
  unfold deco_core.oxygen.OxygenExposure.expose_unchecked
  step as ⟨charged, hcns, hotu⟩
  step with floor_spec as ⟨f, hf⟩
  step as ⟨b, hb⟩
  rw [hf] at hb
  by_cases hp : p.val ≤ DecoSpec.oxygenFloorFx
  · simp only [hp, decide_true] at hb
    simp only [hp, ite_true] at hcns
    simp only [hb, ite_true]
    step as ⟨r, hr1, hr2⟩
    exact ⟨by rw [hr1, hcns]; simp [DecoSpec.cnsStepFx, hp], by rw [hr2]; exact hotu⟩
  · simp only [hp, decide_false] at hb
    simp only [hp, ite_false] at hcns
    simp only [hb, Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨hcns, hotu⟩

/-- The public `accumulate`: a negative pressure or duration is refused and
changes nothing; otherwise both clocks are charged. -/
theorem accumulate_spec (clocks : deco_core.oxygen.OxygenExposure) (p : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (hc : 0 ≤ clocks.cns_fraction.val) (ho : 0 ≤ clocks.otu.val) :
    deco_core.oxygen.OxygenExposure.accumulate clocks p t ⦃ outcome r =>
      if 0 ≤ p.val ∧ 0 ≤ t.val then
        outcome = .Ok () ∧
        r.cns_fraction.val = (if p.val ≤ DecoSpec.oxygenFloorFx then clocks.cns_fraction.val
          else DecoSpec.cnsStepFx p.val t.val.toNat clocks.cns_fraction.val) ∧
        r.otu.val = DecoSpec.otuStepFx p.val t.val.toNat clocks.otu.val
      else (∃ e, outcome = .Err e) ∧ r = clocks ⦄ := by
  have hnn : ∀ (x : Std.I64) f, deco_core.error.nonnegative x f =
      ok (if 0 ≤ x.val then .Ok () else .Err (.InvalidInput f)) := by
    intro x f
    unfold deco_core.error.nonnegative
    by_cases h : 0 ≤ x.val
    · have h' : x ≥ 0#i64 := by scalar_tac
      simp [h, h']
    · have h' : ¬ x ≥ 0#i64 := by scalar_tac
      simp only [h, h', ite_false]
  unfold deco_core.oxygen.OxygenExposure.accumulate
  simp only [hnn, bind_ok]
  by_cases hp : 0 ≤ p.val
  swap
  · simp only [hp, ite_false, false_and, result_branch_err, bind_ok, result_from_residual,
      WP.spec_ok]
    exact ⟨⟨_, rfl⟩, rfl⟩
  by_cases ht : 0 ≤ t.val
  swap
  · simp only [hp, ht, ite_false, ite_true, and_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact ⟨⟨_, rfl⟩, rfl⟩
  simp only [hp, ht, ite_true, and_self, result_branch_ok, bind_ok]
  step as ⟨r, hr1, hr2⟩
  have hsat : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ DecoSpec.satAdd a b := by
    intro a b h1 h2; unfold DecoSpec.satAdd; omega
  have h1 : 0 ≤ r.cns_fraction.val := by
    rw [hr1]; split_ifs with h
    · exact hc
    · unfold DecoSpec.cnsStepFx
      rw [ite_eq_right h]; split_ifs
      · exact hc
      · exact hsat _ _ hc (by positivity)
  have h2 : 0 ≤ r.otu.val := by
    rw [hr2]; unfold DecoSpec.otuStepFx; split_ifs
    · exact ho
    · exact hsat _ _ ho (by positivity)
  simp only [deco_core.oxygen.OxygenExposure.validate, hnn, h1, h2, ite_true, bind_ok, result_branch_ok,
    deco_core.error.computed, core.result.Result.map_err, WP.spec_ok]
  exact ⟨rfl, hr1, hr2⟩

end DecoLink
