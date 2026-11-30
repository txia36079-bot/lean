import Erdos963.MarkedProjection

open Filter

namespace Erdos963

theorem logb_two_two : Real.logb 2 (2 : ℝ) = 1 := by
  exact Real.logb_self_eq_one (by norm_num)

theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, logb_two_two, mul_one]

theorem logb_two_mul_le {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (18 * x) ≤ 5 + Real.logb 2 x := by
  calc
    _ ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℕ) * x) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; linarith)
    _ = _ := by rw [Real.logb_mul (by positivity) hx.ne', logb_two_pow]; norm_num

/-- Enlarging from a block of size `m` to a set of size `n` loses a logarithm of
the ratio, and the change from coefficient 5 to coefficient 6 offsets the
extra iterated logarithm in the heavy-block case. -/
theorem lowerBound_le_blockLowerBound {m n : ℕ} {d : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < d) (hratio : (n : ℝ) ≤ d * m)
    (hL : 4 ≤ Real.logb 2 n) (hdL : Real.logb 2 d ≤ Real.logb 2 n / 2) :
    lowerBound n ≤ blockLowerBound m + Real.logb 2 d + 1 -
      Real.logb 2 (Real.logb 2 (Real.logb 2 n)) := by
  let L := Real.logb 2 n
  let M := Real.logb 2 m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast (hm.trans_le hmn)
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hML : M ≤ L := Real.logb_le_logb_of_le h2 hmR (by exact_mod_cast hmn)
  have hMd : L ≤ Real.logb 2 d + M := by
    have h := Real.logb_le_logb_of_le h2 hnR hratio
    rwa [Real.logb_mul hd.ne' hmR.ne'] at h
  have hM : 2 ≤ M := by dsimp [L] at hMd; linarith
  have hML' : Real.logb 2 M ≤ Real.logb 2 L :=
    Real.logb_le_logb_of_le h2 (by linarith) hML
  have hMd' : Real.logb 2 L ≤ 1 + Real.logb 2 M := by
    have h := Real.logb_le_logb_of_le h2 (show 0 < L by dsimp [L]; linarith)
      (show L ≤ 2 * M by dsimp [L] at hMd ⊢; linarith)
    simpa only [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : M ≠ 0),
      logb_two_two] using h
  have hML'' : Real.logb 2 (Real.logb 2 M) ≤ Real.logb 2 (Real.logb 2 L) :=
    Real.logb_le_logb_of_le h2 (Real.logb_pos h2 (by linarith)) hML'
  change L + (1 / 3 : ℝ) * Real.logb 2 L - 6 * Real.logb 2 (Real.logb 2 L) ≤
    M + (1 / 3 : ℝ) * Real.logb 2 M - 5 * Real.logb 2 (Real.logb 2 M) +
      Real.logb 2 d + 1 - Real.logb 2 (Real.logb 2 L)
  linarith

theorem eventually_dyadic_parameters (N : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      16 ≤ Real.logb 2 n ∧ Real.logb 2 (18 * Real.logb 2 n) ≤ Real.logb 2 n / 2 ∧
      (18 * Real.logb 2 n) * (N : ℝ) ≤ (n : ℝ) ∧ lowerBound n ≤ 2 * Real.logb 2 n := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos hb
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop hb).comp hcast
  have hweak := hcast.eventually
    (Real.isLittleO_log_id_atTop.bound (c := Real.log 2 / (18 * ((N : ℝ) + 1))) (by positivity))
  have hslow := hL.eventually (Real.isLittleO_log_id_atTop.bound (c := Real.log 2 / 4) (by positivity))
  filter_upwards [tendsto_atTop.1 hL (20 : ℝ), hweak, hslow,
    eventually_ge_atTop (1 : ℕ)] with n hn hN hL' hn1
  let L := Real.logb 2 n
  have hLn : 0 < L := by dsimp [L]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hLN : 18 * L * (N : ℝ) ≤ (n : ℝ) := by
    have h : Real.log n ≤ Real.log 2 * n / (18 * ((N : ℝ) + 1)) := by
      calc
        Real.log n ≤ ‖Real.log n‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ (Real.log 2 / (18 * ((N : ℝ) + 1))) * n := by
          simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hn0.le] using hN
        _ = _ := by ring
    dsimp [L, Real.logb]
    have hk : Real.log n * (18 * ((N : ℝ) + 1)) ≤ Real.log 2 * n :=
      (le_div_iff₀ (show 0 < 18 * ((N : ℝ) + 1) by positivity)).mp h
    suffices h : 18 * Real.log n * (N : ℝ) ≤ (n : ℝ) * Real.log 2 by
      calc
        18 * (Real.log n / Real.log 2) * N =
          (18 * Real.log n * N) / Real.log 2 := by ring
        _ ≤ (n : ℝ) := (div_le_iff₀ hlog2).mpr h
    nlinarith [Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]
  have hL'aux : Real.logb 2 L ≤ L / 4 := by
    change ‖Real.log L‖ ≤ Real.log 2 / 4 * ‖L‖ at hL'
    dsimp [Real.logb]
    apply (div_le_iff₀ hlog2).mpr
    have h := (le_abs_self (Real.log L)).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hLn.le] using hL')
    linarith
  have h18 : Real.logb 2 (18 * L) ≤ L / 2 := by
    have h := logb_two_mul_le hLn
    dsimp [L] at hL'aux h ⊢
    linarith
  have hlow : lowerBound n ≤ 2 * L := by
    have hLL : 1 ≤ Real.logb 2 L := by
      rw [← logb_two_two]
      exact Real.logb_le_logb_of_le hb (by norm_num) (by dsimp [L]; linarith)
    have hLLL := Real.logb_nonneg hb hLL
    change L + 1 / 3 * Real.logb 2 L - 6 * Real.logb 2 (Real.logb 2 L) ≤ 2 * L
    linarith
  exact ⟨by linarith, h18, hLN, hlow⟩

end Erdos963
