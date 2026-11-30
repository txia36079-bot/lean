import Erdos963.LocalScales
import Erdos963.PrimeCount

open Filter

namespace Erdos963

local notation "lg" => Real.logb 2

private theorem smallPrime_ratio {H t : ℕ} {L : ℝ} (hL : 0 < L) (hHpos : 0 < (H : ℝ))
    (hHlog : 16 ≤ lg H) (ht : 8 ≤ t) (htlog : (H : ℝ) / 4 ≤ t * lg H)
    (hscale : 1024 * lg L ≤ H) :
    (2 : ℝ) ^ t * L ^ 16 ≤ (H : ℝ) ^ (t / 4) := by
  have hk : (t : ℝ) ≤ 8 * ((t / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show t ≤ 8 * (t / 4) by omega)
  have htk : (t : ℝ) * lg H ≤ 8 * ((t / 4 : ℕ) : ℝ) * lg H :=
    mul_le_mul_of_nonneg_right hk (by linarith)
  have htw : 16 * (t : ℝ) ≤ t * lg H := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hHlog (Nat.cast_nonneg t)
  have hll : 256 * lg L ≤ t * lg H := by linarith
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have htk' :
      (t : ℝ) * lg H ≤ 8 * (((t / 4 : ℕ) : ℝ) * lg H) := by
    simpa [mul_assoc] using htk
  norm_num at *
  linarith

private theorem smallPrime_budget_of_ratio {m T H B t : ℕ} {L : ℝ}
    (hm : 0 < m) (hB : B ≤ m) (hH : 0 < H)
    (hratio : (2 : ℝ) ^ t * L ^ 16 ≤ (H : ℝ) ^ (t / 4))
    (hpoly : 64 * (T : ℝ) ^ 3 ≤ L ^ 16)
    (hpoly' : (64 * (T : ℝ) ^ 3) ^ 2 < m)
    (hpow : ((2 : ℝ) ^ t) ^ 2 ≤ m) :
    (8 * T ^ 3) * (4 * 2 ^ t * (B / H ^ (t / 4) + 1)) < m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let q := H ^ (t / 4)
  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q from pow_pos hH _)
  have hdiv : ((B / q : ℕ) : ℝ) ≤ (B : ℝ) / q := by
    apply (le_div_iff₀ hqR).mpr
    exact_mod_cast Nat.div_mul_le_self B q
  have hB' : (B : ℝ) ≤ (m : ℝ) := by exact_mod_cast hB
  have hratio' : (2 : ℝ) ^ t * L ^ 16 ≤ (q : ℝ) := by
    simpa only [q, Nat.cast_pow] using hratio
  have hterm₁ : 64 * (T : ℝ) ^ 3 * (2 : ℝ) ^ t * ((B / q : ℕ) : ℝ) ≤ m := by
    calc
      _ ≤ L ^ 16 * (2 : ℝ) ^ t * ((B / q : ℕ) : ℝ) := by gcongr
      _ ≤ (q : ℝ) * ((B / q : ℕ) : ℝ) := by
        gcongr
        simpa only [mul_comm] using hratio'
      _ ≤ (B : ℝ) := by
        have h := (le_div_iff₀ hqR).mp hdiv
        simpa only [mul_comm] using h
      _ ≤ (m : ℝ) := hB'
  have hterm₂ : 64 * (T : ℝ) ^ 3 * (2 : ℝ) ^ t < m := by
    apply (sq_lt_sq₀ (by positivity) hmR.le).mp
    rw [mul_pow, pow_two (m : ℝ)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hpoly' hpow (by positivity) hmR
  have hfinal : (8 : ℝ) * (T : ℝ) ^ 3 *
      (4 * 2 ^ t * (((B / q : ℕ) : ℝ) + 1)) < m := by linarith
  exact_mod_cast hfinal

/-- Eventually, every subset of at least half of the small-prime window has
an insufficient CRT majority bound to contain a retained fine box. -/
theorem eventually_small_prime_budget :
    ∀ᶠ m : ℕ in atTop,
      ∀ B : ℕ, B ≤ m → ∀ t : ℕ, t ≤ (primesInWindow (localSmallBase 1024 m)).card →
      (primesInWindow (localSmallBase 1024 m)).card < 2 * t →
      (8 * (localFineCount m) ^ 3) *
        (4 * 2 ^ t * (B / (localSmallBase 1024 m) ^ (t / 4) + 1)) < m := by
  have hHlim := tendsto_localSmallBase 1024 (by norm_num)
  have hHslow := hHlim.eventually
    ((Real.isLittleO_logb_id_atTop (b := 2)).bound (c := 1 / 64) (by norm_num)
      |> (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually)
  have hLLslow := eventually_localLogLog_le (ε := 1 / (8 * 1025)) (by norm_num)
  let c : ℝ := 64 * 101 ^ 3
  have hc : 0 < c := by unfold c; positivity
  have hpoly := eventually_localLog_pow_le 6 (ε := 1 / (2 * c ^ 2)) (by positivity)
  filter_upwards [tendsto_atTop.1 tendsto_localLog c,
    tendsto_atTop.1 tendsto_localLogLog 1,
    tendsto_atTop.1 hHlim (2 ^ 16),
    hHlim.eventually eventually_card_primesInWindow, hHslow, hLLslow, hpoly,
    eventually_gt_atTop 0] with m hL hl hH hpr hslow hLL hpoly hm
  let T := localFineCount m
  let H := localSmallBase 1024 m
  let L := lg m
  have hLpos : 0 < L := hc.trans_le hL
  have hLone : 1 ≤ L := (show 1 ≤ c by unfold c; norm_num).trans hL
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have hHposR : 0 < (H : ℝ) := by exact_mod_cast hHpos
  have hHlog : 16 ≤ lg H := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (2 : ℝ) ^ 16 by positivity)
      (show (2 : ℝ) ^ 16 ≤ H by exact_mod_cast hH)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h
    exact h
  have hHslow' : lg H ≤ (H : ℝ) / 64 := by
    have h : ‖lg H‖ ≤ (1 / 64 : ℝ) * ‖(H : ℝ)‖ := by simpa only [id_eq] using hslow
    exact (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, abs_of_nonneg hHposR.le, div_eq_mul_inv, mul_comm] using h)
  have hHmin : 1024 * lg L ≤ (H : ℝ) := by
    simpa using (localSmallBase_bounds (a := 1024) hl).1
  have hHmax : (H : ℝ) ≤ L / 8 := by
    have h := (localSmallBase_bounds (a := 1024) hl).2
    norm_num at h hLL
    linarith
  have hT : (T : ℝ) ≤ 101 * L := (localFineCount_bounds hLone).2
  have hfactor : 64 * (T : ℝ) ^ 3 ≤ c * L ^ 3 := by
    calc
      _ ≤ 64 * (101 * L) ^ 3 := by gcongr
      _ = _ := by unfold c; ring
  have hsmall : 64 * (T : ℝ) ^ 3 ≤ L ^ 16 := by
    refine hfactor.trans ?_
    calc
      c * L ^ 3 ≤ L * L ^ 3 := by gcongr
      _ = L ^ 4 := by ring
      _ ≤ L ^ 16 := pow_le_pow_right₀ hLone (by norm_num)
  have hpoly' : (64 * (T : ℝ) ^ 3) ^ 2 < (m : ℝ) := by
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    calc
      _ ≤ (c * L ^ 3) ^ 2 := by gcongr
      _ = c ^ 2 * L ^ 6 := by ring
      _ ≤ c ^ 2 * ((1 / (2 * c ^ 2)) * (m : ℝ)) := by gcongr
      _ = (m : ℝ) / 2 := by field_simp
      _ < (m : ℝ) := by linarith
  have hpr' : (H : ℝ) / 2 ≤ ((primesInWindow H).card : ℝ) * lg H := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogH : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
    have hp := (div_le_iff₀ hlogH).mp hpr
    dsimp [Real.logb]
    rw [← mul_div_assoc, le_div_iff₀ hlog2]
    linarith
  intro B hB t ht ht'
  have htcard : ((primesInWindow H).card : ℝ) ≤ 2 * (t : ℝ) := by
    exact_mod_cast ht'.le
  have htlog : (H : ℝ) / 4 ≤ t * lg H := by
    have hh := mul_le_mul_of_nonneg_right htcard (show 0 ≤ lg H by linarith)
    linarith
  have ht₈ : 8 ≤ t := by
    by_contra! h
    have htR : (t : ℝ) ≤ 8 := by exact_mod_cast h.le
    have hbound : (t : ℝ) * lg H ≤ (8 : ℝ) * ((H : ℝ) / 64) :=
      mul_le_mul_of_nonneg htR hHslow' (by linarith) (by positivity)
    linarith
  have hwindow : (primesInWindow H).card ≤ 4 * H := by
    calc
      _ ≤ (Finset.Ioc H (4 * H)).card :=
        Finset.card_le_card (fun p hp => Finset.mem_Ioc.2
          ⟨(mem_primesInWindow.mp hp).1, (mem_primesInWindow.mp hp).2.1⟩)
      _ ≤ _ := by rw [Nat.card_Ioc]; omega
  have htH : (t : ℝ) ≤ 4 * H := by exact_mod_cast ht.trans hwindow
  have hpow : ((2 : ℝ) ^ t) ^ 2 ≤ (m : ℝ) := by
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hmR).mp
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one]
    norm_num
    change 2 * (t : ℝ) ≤ L
    linarith
  exact smallPrime_budget_of_ratio hm hB hHpos
    (smallPrime_ratio hLpos hHposR hHlog ht₈ htlog hHmin) hsmall hpoly' hpow

end Erdos963
