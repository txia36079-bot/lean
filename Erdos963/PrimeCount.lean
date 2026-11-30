import Mathlib

open Filter
open scoped Nat.Prime

namespace Erdos963

/-- An interval of fixed aspect ratio suffices for both prime choices in Theorem 4.2.
The factor four permits a direct use of mathlib's Chebyshev bounds. -/
def primesInWindow (x : ℕ) : Finset ℕ :=
  Nat.primesLE (4 * x) \ Nat.primesLE x

theorem mem_primesInWindow {x p : ℕ} :
    p ∈ primesInWindow x ↔ x < p ∧ p ≤ 4 * x ∧ p.Prime := by
  simp only [primesInWindow, Finset.mem_sdiff, Nat.mem_primesLE]
  grind

theorem eventually_card_primesInWindow :
    ∀ᶠ x : ℕ in atTop,
      (Real.log 2 / 2) * (x : ℝ) / Real.log x ≤ (primesInWindow x).card := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hupper := hcast.eventually
    (Chebyshev.eventually_primeCounting_le (ε := c / 4) (by positivity))
  have hlog := (show Tendsto (fun x : ℕ => (4 : ℝ) * x + 1) atTop atTop by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hcast (max 0 b)] with x hx
    have hx' : b ≤ (x : ℝ) := (le_max_right 0 b).trans hx
    have hx0 : 0 ≤ (x : ℝ) := by positivity
    linarith).eventually
      (Real.isLittleO_log_id_atTop.bound (c := c / 20) (by positivity))
  filter_upwards [hupper, hlog, eventually_ge_atTop 256] with x hu hl hx
  have hx1 : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hx0 : 0 < (x : ℝ) := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have h4pos : 0 < Real.log ((4 * x : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have hfour : Real.log (4 : ℝ) = 2 * c := by
    change Real.log (4 : ℝ) = 2 * Real.log 2
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogmin : 8 * c ≤ Real.log x := by
    have hx' : (2 : ℝ) ^ (8 : ℕ) ≤ x := by
      norm_num
      exact_mod_cast hx
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (8 : ℕ)) hx'
    rwa [Real.log_pow] at hh
  have hlog4 : Real.log ((4 * x : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * Real.log x := by
    push_cast
    norm_num [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx0.ne', hfour]
    linarith
  have hl' : Real.log ((4 * x : ℕ) + 1 : ℝ) ≤ c * x / 4 := by
    simp only [Real.norm_eq_abs, id] at hl
    push_cast
    have h := (le_abs_self _).trans hl
    rw [abs_of_nonneg (by positivity)] at h
    nlinarith
  have hlo' := Chebyshev.pi_ge (4 * x)
  have hlo : 3 * c * x / Real.log x ≤ (Nat.primeCounting (4 * x) : ℝ) := by
    apply le_trans _ hlo'
    apply (div_le_div_iff₀ hlogx h4pos).mpr
    have ha := mul_le_mul_of_nonneg_left hlog4 (by positivity : 0 ≤ 3 * c * x)
    have hb := mul_le_mul_of_nonneg_right hl' hlogx.le
    push_cast at *
    change 3 * c * x * Real.log (4 * x) ≤ (4 * x * c - Real.log (4 * x + 1)) * Real.log x
    linarith
  have hup : (Nat.primeCounting x : ℝ) ≤ (9 / 4 : ℝ) * c * x / Real.log x := by
    simpa only [Nat.floor_natCast, hfour, show 2 * c + c / 4 = (9 / 4 : ℝ) * c by ring]
      using hu
  have hsub : Nat.primesLE x ⊆ Nat.primesLE (4 * x) :=
    Nat.primesLE_mono (by omega)
  have hcard :
      (primesInWindow x).card + Nat.primeCounting x = Nat.primeCounting (4 * x) := by
    rw [primesInWindow, Finset.card_sdiff_of_subset hsub]
    simp
    have := Nat.monotone_primeCounting (show x ≤ 4 * x by omega)
    omega
  have hc' : ((primesInWindow x).card : ℝ) + Nat.primeCounting x =
      (Nat.primeCounting (4 * x) : ℝ) := by exact_mod_cast hcard
  have hdiff : 3 * c * x / Real.log x - (9 / 4 : ℝ) * c * x / Real.log x ≤
      ((primesInWindow x).card : ℝ) := by linarith
  change c / 2 * x / Real.log x ≤ ((primesInWindow x).card : ℝ)
  refine le_trans ?_ hdiff
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hlogx.le
  nlinarith [mul_nonneg hc.le hx0.le]

end Erdos963
