import Mathlib

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace Erdos963

/-- A centered open arc, parametrized by its length. -/
def arc (c : UnitAddCircle) (p : ℝ) : Set UnitAddCircle :=
  Metric.ball c (p / 2)

theorem measurableSet_arc (c : UnitAddCircle) (p : ℝ) : MeasurableSet (arc c p) :=
  measurableSet_ball

/-- Membership in a centered arc is closeness to the center modulo an integer. -/
theorem circle_coe_mem_arc_iff {x y p : ℝ} :
    (x : UnitAddCircle) ∈ arc (y : UnitAddCircle) p ↔ ∃ k : ℤ, |x - y - k| < p / 2 := by
  change dist (x : UnitAddCircle) (y : UnitAddCircle) < p / 2 ↔ _
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  exact ⟨fun h => ⟨round (x - y), h⟩, fun ⟨k, hk⟩ => (round_le _ k).trans_lt hk⟩

theorem volume_arc (c : UnitAddCircle) {p : ℝ} (hp : p ≤ 1) :
    volume (arc c p) = ENNReal.ofReal p := by
  rw [arc, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]
  congr 1
  rw [show (2 : ℝ) * (p / 2) = p by ring, min_eq_right hp]

theorem measure_arc (c : UnitAddCircle) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    volume.real (arc c p) = p := by
  rw [Measure.real, volume_arc c hp₁, ENNReal.toReal_ofReal hp₀]

theorem circle_measurePreserving_nsmul (n : ℕ) (hn : 0 < n) :
    MeasurePreserving (fun x : UnitAddCircle => n • x) volume volume := by
  simpa only [natCast_zsmul] using
    (measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne'))

theorem measurableSet_arc_hit (n : ℕ) (c : UnitAddCircle) (p : ℝ) :
    MeasurableSet {x : UnitAddCircle | n • x ∈ arc c p} :=
  (measurableSet_arc c p).preimage (continuous_id.nsmul n).measurable

theorem measure_arc_hit (n : ℕ) (hn : 0 < n) (c : UnitAddCircle)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    volume.real {x : UnitAddCircle | n • x ∈ arc c p} = p := by
  change (volume ((fun x : UnitAddCircle => n • x) ⁻¹' arc c p)).toReal = p
  rw [(circle_measurePreserving_nsmul n hn).measure_preimage
    (measurableSet_arc c p).nullMeasurableSet, volume_arc c hp₁, ENNReal.toReal_ofReal hp₀]


private noncomputable def gridShift (v : ℕ) (k : Fin v) : UnitAddCircle :=
  (((k.val : ℝ) / (v : ℝ) : ℝ) : UnitAddCircle)

private theorem nsmul_gridShift (v : ℕ) (k : Fin v) :
    v • gridShift v k = 0 := by
  have hv : (v : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  have hm : (v : ℝ) * ((k.val : ℝ) / v) = (k.val : ℝ) := by field_simp
  rw [gridShift, ← AddCircle.coe_nsmul, nsmul_eq_mul, hm]
  exact (@AddCircle.coe_eq_zero_iff ℝ _ 1 _).mpr
    ⟨(k.val : ℤ), by simp [zsmul_eq_mul]⟩

private theorem card_int_Icc_ceil_floor_le {l r : ℝ} (hlr : l ≤ r) :
    ((Finset.Icc ⌈l⌉ ⌊r⌋).card : ℝ) ≤ r - l + 1 := by
  by_cases h : ⌈l⌉ ≤ ⌊r⌋ + 1
  · have hcast : ((Finset.Icc ⌈l⌉ ⌊r⌋).card : ℝ) =
        (⌊r⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le _ _ h
    rw [hcast]
    linarith [Int.floor_le r, Int.le_ceil l]
  · rw [Finset.Icc_eq_empty_of_lt (show ⌊r⌋ < ⌈l⌉ by omega), Finset.card_empty, Nat.cast_zero]
    linarith

open Classical in
/-- An arc meets at most `v*p+1` among the `v` translates of a point by the
equally spaced subgroup, even after a multiplier coprime to `v`. -/
private theorem card_grid_hits_le (u v : ℕ) (hv : 0 < v) (hc : u.Coprime v)
    (x c : UnitAddCircle) {p : ℝ} (hp : 0 ≤ p) :
    (((Finset.univ : Finset (Fin v)).filter
      (fun k => u • (x + gridShift v k) ∈ arc c p)).card : ℝ) ≤ (v : ℝ) * p + 1 := by
  classical
  obtain ⟨x⟩ := x
  obtain ⟨r⟩ := c
  let S := (Finset.univ : Finset (Fin v)).filter
    (fun k => u • ((x : UnitAddCircle) + gridShift v k) ∈ arc (r : UnitAddCircle) p)
  let t : ℝ := (v : ℝ) * ((u : ℝ) * x - r)
  let L : ℝ := -((v : ℝ) * p / 2) - t
  let R : ℝ := (v : ℝ) * p / 2 - t
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hL : L ≤ R := by dsimp [L, R]; linarith [mul_nonneg hvR.le hp]
  have hlift (k : S) : ∃ j : ℤ,
      |(u : ℝ) * (x + (k.val.val : ℝ) / v) - r - j| < p / 2 := by
    apply circle_coe_mem_arc_iff.mp
    have hhit := (Finset.mem_filter.mp k.property).2
    simpa only [gridShift, ← AddCircle.coe_add, ← AddCircle.coe_nsmul, nsmul_eq_mul] using hhit
  let f (k : S) : ℤ := (u : ℤ) * (k.val.val : ℤ) - (v : ℤ) * (hlift k).choose
  have hf (k : S) : f k ∈ Finset.Icc ⌈L⌉ ⌊R⌋ := by
    -- The two sides of the scaled inequality give the integer bounds.
    have heq : (v : ℝ) * ((u : ℝ) * (x + (k.val.val : ℝ) / v) - r - (hlift k).choose) =
        t + (f k : ℝ) := by
      have hm : (v : ℝ) * ((k.val.val : ℝ) / v) = (k.val.val : ℝ) := by
        field_simp
      dsimp only [t, f]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linear_combination (u : ℝ) * hm
    have hs' : |t + (f k : ℝ)| < (v : ℝ) * p / 2 := by
      rw [← heq]
      have h := mul_lt_mul_of_pos_left (hlift k).choose_spec hvR
      rw [abs_mul, abs_of_pos hvR]
      simpa only [mul_div_assoc] using h
    obtain ⟨ha, hb⟩ := abs_lt.mp hs'
    apply Finset.mem_Icc.mpr
    exact ⟨Int.ceil_le.mpr (by dsimp [L]; linarith), Int.le_floor.mpr (by dsimp [R]; linarith)⟩
  have hfcast (k : S) : (f k : ZMod v) = (u : ZMod v) * (k.val.val : ZMod v) := by
    simp [f]
  have hinj : Function.Injective f := by
    intro k l he
    have he' := congrArg (fun z : ℤ => (z : ZMod v)) he
    rw [hfcast, hfcast] at he'
    have he'' := (ZMod.isUnit_iff_coprime u v).mpr hc |>.mul_left_cancel he'
    apply Subtype.ext
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt k.val.isLt, ZMod.val_natCast_of_lt l.val.isLt] using
      congrArg ZMod.val he''
  have hcard := Finset.card_le_card_of_injective
    (f := fun k : S => (⟨f k, hf k⟩ : (Finset.Icc ⌈L⌉ ⌊R⌋ : Finset ℤ))) (by
      intro x y h
      exact hinj (congrArg Subtype.val h))
  change (S.card : ℝ) ≤ (v : ℝ) * p + 1
  calc
    _ ≤ ((Finset.Icc ⌈L⌉ ⌊R⌋).card : ℝ) := by exact_mod_cast hcard
    _ ≤ R - L + 1 := card_int_Icc_ceil_floor_le hL
    _ = _ := by dsimp [L, R]; ring


private theorem measure_joint_hit_coprime_le (u v : ℕ) (hv : 0 < v) (hc : u.Coprime v)
    (c : UnitAddCircle) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    volume.real {x : UnitAddCircle | u • x ∈ arc c p ∧ v • x ∈ arc c p} ≤
      p * (p + 1 / (v : ℝ)) := by
  classical
  let A : Set UnitAddCircle := {x | u • x ∈ arc c p ∧ v • x ∈ arc c p}
  let B : Set UnitAddCircle := {x | v • x ∈ arc c p}
  let F (k : Fin v) : Set UnitAddCircle :=
    {x | u • (x + gridShift v k) ∈ arc c p ∧ v • x ∈ arc c p}
  have hA : MeasurableSet A := (measurableSet_arc_hit u c p).inter
    (measurableSet_arc_hit v c p)
  have hB : MeasurableSet B := measurableSet_arc_hit v c p
  have hBvol : volume.real B = p := measure_arc_hit v hv c hp₀ hp₁
  have hF_eq (k : Fin v) : F k = (fun x => x + gridShift v k) ⁻¹' A := by
    ext x
    simp only [F, A, Set.mem_ofPred_eq, Set.mem_preimage, nsmul_add, nsmul_gridShift, add_zero]
  have hF (k : Fin v) : MeasurableSet (F k) := by
    rw [hF_eq]
    exact hA.preimage (measurePreserving_add_right (volume : Measure UnitAddCircle)
      (gridShift v k)).measurable
  have hFvol (k : Fin v) : volume.real (F k) = volume.real A := by
    rw [Measure.real, Measure.real, hF_eq, (measurePreserving_add_right volume
      (gridShift v k)).measure_preimage hA.nullMeasurableSet]
  let f (k : Fin v) : UnitAddCircle → ℝ := (F k).indicator 1
  let g : UnitAddCircle → ℝ := B.indicator fun _ => (v : ℝ) * p + 1
  have hf (k : Fin v) : Integrable (f k) volume := (integrable_const 1).indicator (hF k)
  have hg : Integrable g volume := (integrable_const _).indicator hB
  have hpoint (x : UnitAddCircle) : (∑ k : Fin v, f k x) ≤ g x := by
    by_cases hx : v • x ∈ arc c p
    · have hits (k : Fin v) :
          f k x = if u • (x + gridShift v k) ∈ arc c p then 1 else 0 := by
        simp [f, F, Set.indicator, hx]
      change (∑ k : Fin v, f k x) ≤ _
      simp_rw [hits]
      rw [Finset.sum_boole]
      simpa [g, B, Set.indicator, hx] using card_grid_hits_le u v hv hc x c hp₀
    · simp [f, F, g, B, hx]
  have hbound : (v : ℝ) * volume.real A ≤ ((v : ℝ) * p + 1) * p := by
    calc
      _ = ∑ k : Fin v, volume.real (F k) := by simp [hFvol, nsmul_eq_mul]
      _ = ∫ x, ∑ k : Fin v, f k x := by
        rw [integral_finsetSum _ fun k _ => hf k]
        simp [f, hF]
      _ ≤ ∫ x, g x :=
        integral_mono (integrable_finsetSum _ fun k _ => hf k) hg hpoint
      _ = _ := by
        change (∫ x, B.indicator (fun _ : UnitAddCircle => (v : ℝ) * p + 1) x) = _
        rw [integral_indicator_const _ hB, hBvol, smul_eq_mul, mul_comm]
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  apply (mul_le_mul_iff_right₀ hvR).mp
  convert hbound using 1
  field_simp

private theorem measure_joint_hit_ordered_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : UnitAddCircle) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    volume.real {x : UnitAddCircle | a • x ∈ arc c p ∧ b • x ∈ arc c p} ≤
      p * (p + 1 / ((b / Nat.gcd a b : ℕ) : ℝ)) := by
  let d := Nat.gcd a b
  let u := a / d
  let v := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hd
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  have hdu : d * u = a := by simpa only [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hdv : d * v = b := by simpa only [Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  let A : Set UnitAddCircle := {x | u • x ∈ arc c p ∧ v • x ∈ arc c p}
  have hA : MeasurableSet A := (measurableSet_arc_hit u c p).inter
    (measurableSet_arc_hit v c p)
  have heq :
      {x : UnitAddCircle | a • x ∈ arc c p ∧ b • x ∈ arc c p} =
        (fun x => d • x) ⁻¹' A := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, ← mul_nsmul, hdu, hdv]
  rw [heq, Measure.real, (circle_measurePreserving_nsmul d hd).measure_preimage hA.nullMeasurableSet]
  exact measure_joint_hit_coprime_le u v hv hc c hp₀ hp₁

/-- The one-coordinate joint hit bound, with the reduced denominator equal
to the larger of the two positive multipliers divided by their gcd. -/
theorem measure_joint_hit_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : UnitAddCircle) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    volume.real {x : UnitAddCircle | a • x ∈ arc c p ∧ b • x ∈ arc c p} ≤
      p * (p + 1 / ((max a b / Nat.gcd a b : ℕ) : ℝ)) := by
  rcases le_total a b with hab | hba
  · simpa only [max_eq_right hab] using measure_joint_hit_ordered_le a b ha hb c hp₀ hp₁
  · rw [max_eq_left hba, Nat.gcd_comm a b]
    simpa only [and_comm] using measure_joint_hit_ordered_le b a hb ha c hp₀ hp₁

end Erdos963
