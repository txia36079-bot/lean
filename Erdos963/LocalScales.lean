import Mathlib

open Filter Asymptotics

namespace Erdos963

local notation "lg" => Real.logb 2

/-- Number of intervals in each coordinate of the fine partition. -/
noncomputable def localFineCount (m : ℕ) : ℕ := ⌈100 * lg m⌉₊

/-- Maximum number of integers in the first coordinate of a fine box. -/
noncomputable def localFineWidth (m : ℕ) : ℕ := m / localFineCount m + 1

/-- Number of intervals in each coordinate of the coarse partition. -/
noncomputable def localCoarseCount (m : ℕ) : ℕ := ⌈800 * lg (lg m)⌉₊

/-- Lower endpoint of the interval used to select the small prime. -/
noncomputable def localSmallBase (a m : ℕ) : ℕ := ⌈(a : ℝ) * lg (lg m)⌉₊

theorem tendsto_localLog :
    Tendsto (fun m : ℕ => lg m) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    tendsto_natCast_atTop_atTop

theorem tendsto_localLogLog :
    Tendsto (fun m : ℕ => lg (lg m)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_localLog

theorem eventually_localLog_pow_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (lg m) ^ k ≤ ε * (m : ℝ) := by
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have h := hcast.eventually ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := k)).bound hε)
  filter_upwards [h] with m hm
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)] using hm)

theorem eventually_localLogLog_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, lg (lg m) ≤ ε * lg m := by
  have h := tendsto_localLog.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).bound hε)
  filter_upwards [h, tendsto_atTop.1 tendsto_localLog (0 : ℝ)] with m hm hL
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hL] using hm)

theorem localFineCount_bounds {m : ℕ} (hL : 1 ≤ lg m) :
    100 * lg m ≤ (localFineCount m : ℝ) ∧ (localFineCount m : ℝ) ≤ 101 * lg m := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one (a := 100 * lg m) (by positivity [hL])
  unfold localFineCount
  linarith

theorem localCoarseCount_bounds {m : ℕ} (hl : 1 ≤ lg (lg m)) :
    800 * lg (lg m) ≤ (localCoarseCount m : ℝ) ∧
      (localCoarseCount m : ℝ) ≤ 801 * lg (lg m) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one (a := 800 * lg (lg m)) (by positivity [hl])
  unfold localCoarseCount
  linarith

theorem localSmallBase_bounds {a m : ℕ} (hl : 1 ≤ lg (lg m)) :
    (a : ℝ) * lg (lg m) ≤ (localSmallBase a m : ℝ) ∧
      (localSmallBase a m : ℝ) ≤ ((a : ℝ) + 1) * lg (lg m) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one (a := (a : ℝ) * lg (lg m)) (by positivity [hl])
  unfold localSmallBase
  linarith

theorem tendsto_localSmallBase (a : ℕ) (ha : 0 < a) :
    Tendsto (localSmallBase a) atTop atTop := by
  apply tendsto_atTop.2
  intro H
  have h : Tendsto (fun m : ℕ => (a : ℝ) * lg (lg m)) atTop atTop :=
    tendsto_localLogLog.const_mul_atTop (by exact_mod_cast ha)
  filter_upwards [tendsto_atTop.1 h (H : ℝ)] with m hm
  exact_mod_cast hm.trans (show (a : ℝ) * lg (lg m) ≤ ↑(localSmallBase a m) from Nat.le_ceil _)

theorem eventually_localFineWidth_le :
    ∀ᶠ m : ℕ in atTop, localFineWidth m ≤ m := by
  filter_upwards [tendsto_atTop.1 tendsto_localLog (1 : ℝ), eventually_ge_atTop 2] with m hL hm
  have hT : 1 < localFineCount m := by
    have h := (localFineCount_bounds hL).1
    have hh : (1 : ℝ) < localFineCount m := by linarith
    exact_mod_cast hh
  unfold localFineWidth
  exact Nat.succ_le_of_lt (Nat.div_lt_self (by omega) hT)

theorem localFineWidth_mul_bound {m : ℕ} (hT : 0 < localFineCount m) :
    m ≤ localFineCount m * localFineWidth m := by
  exact (Nat.lt_mul_div_succ m hT).le

theorem localFineWidth_div_bound {m : ℕ} (hL : 1 ≤ lg m)
    (hm : localFineCount m ≤ m) :
    (localFineWidth m : ℝ) / m ≤ 1 / (50 * lg m) := by
  have hT := (localFineCount_bounds hL).1
  have hTp : 0 < (localFineCount m : ℝ) := by linarith
  have hm' : (localFineCount m : ℝ) ≤ m := by exact_mod_cast hm
  have hmp := hTp.trans_le hm'
  have hd : (localFineWidth m : ℝ) ≤ (m : ℝ) / (localFineCount m : ℝ) + 1 := by
    unfold localFineWidth
    push_cast
    gcongr
    apply (le_div_iff₀ hTp).mpr
    exact_mod_cast Nat.div_mul_le_self m (localFineCount m)
  have h1 : (1 : ℝ) ≤ (m : ℝ) / (localFineCount m : ℝ) := by
    rw [le_div_iff₀ hTp, one_mul]
    exact hm'
  calc
    (localFineWidth m : ℝ) / m ≤ ((m : ℝ) / (localFineCount m : ℝ) + 1) / m :=
      div_le_div_of_nonneg_right hd hmp.le
    _ ≤ ((m : ℝ) / (localFineCount m : ℝ) + (m : ℝ) / (localFineCount m : ℝ)) / m :=
      div_le_div_of_nonneg_right (by linarith) hmp.le
    _ = 2 / (localFineCount m : ℝ) := by field_simp; ring
    _ ≤ 1 / (50 * lg m) := by
      apply (div_le_div_iff₀ hTp (by positivity [hL])).mpr
      linarith

end Erdos963
