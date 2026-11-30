import Erdos963.LocalScales
import Erdos963.PrimeCount
import Erdos963.MarkedProjection

open Filter Asymptotics

namespace Erdos963

local notation "lg" => Real.logb 2

/-- Bounded logarithmic loss from the three coarse coordinates, the two prime
windows, the cardinality of the pivot set, and the integer logarithm. -/
noncomputable def localSizeLoss (a : ℕ) : ℝ :=
  9 + 3 * lg (801 : ℝ) + lg (4 * ((a : ℝ) + 1))

private theorem le_logb_natLog {d : ℕ} (hd : 0 < d) :
    (Nat.log 2 d : ℝ) ≤ lg d := by
  rw [← Real.natFloor_logb_natCast 2 d]
  exact Nat.floor_le (Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ d by omega)))

private theorem logb_lt_natLog_succ (d : ℕ) : lg d < (Nat.log 2 d : ℝ) + 1 := by
  rw [← Real.natFloor_logb_natCast 2 d]
  exact Nat.lt_floor_add_one _

private theorem logb_two_mul_self (x : ℝ) (hx : 0 < x) : lg (2 * x) = 1 + lg x := by
  rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num)]

private theorem coarse_log_lower {a m h p d P : ℕ}
    (hm : 0 < m) (hl : 1 ≤ lg (lg m))
    (hh : h ∈ primesInWindow (localSmallBase a m))
    (hp : p ∈ primesInWindow P) (hP : 0 < P) (hd : 0 < d)
    (hsize : m ≤ 64 * (localCoarseCount m ^ 3 * h * p) * d) :
    lg m - lg P - 4 * lg (lg (lg m)) - localSizeLoss a ≤ (Nat.log 2 d : ℝ) := by
  let l := lg (lg m)
  let K : ℝ := localCoarseCount m
  have hlp : 0 < l := by dsimp [l]; linarith
  have hK : 0 < K := by
    have hb := (localCoarseCount_bounds hl).1
    dsimp [K, l] at *
    linarith
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (mem_primesInWindow.mp hp).2.2.pos
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast (mem_primesInWindow.mp hh).2.2.pos
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hP0 : 0 < (P : ℝ) := by exact_mod_cast hP
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsize' : (m : ℝ) ≤ 64 * (K ^ 3 * h * p) * d := by
    dsimp [K]
    exact_mod_cast hsize
  have hlogsize := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm0 hsize'
  have h64 : lg (64 : ℝ) = 6 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by positivity) hd0.ne',
    Real.logb_mul (by norm_num) (by positivity),
    Real.logb_mul (by positivity) hp0.ne', Real.logb_mul (by positivity) hh0.ne',
    Real.logb_pow, h64] at hlogsize
  have hK' : lg K ≤ lg (801 : ℝ) + lg l := by
    have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hK
      (show K ≤ 801 * l from (localCoarseCount_bounds hl).2)
    rwa [Real.logb_mul (by norm_num) hlp.ne'] at he
  have hh' : lg h ≤ lg (4 * ((a : ℝ) + 1)) + lg l := by
    have hh' : (h : ℝ) ≤ 4 * (localSmallBase a m : ℝ) := by
      exact_mod_cast (mem_primesInWindow.mp hh).2.1
    have hhmax := mul_le_mul_of_nonneg_left (localSmallBase_bounds (a := a) hl).2
      (show (0 : ℝ) ≤ 4 by norm_num)
    have hb : (h : ℝ) ≤ (4 * ((a : ℝ) + 1)) * l :=
      hh'.trans (by simpa [mul_assoc, l] using hhmax)
    have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hh0 hb
    rwa [Real.logb_mul (by positivity) hlp.ne'] at he
  have hp' : lg p ≤ 2 + lg P := by
    have hp' : (p : ℝ) ≤ 4 * (P : ℝ) := by exact_mod_cast (mem_primesInWindow.mp hp).2.1
    have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp0 hp'
    rw [show (4 : ℝ) * (P : ℝ) = 2 * (2 * P) by ring,
      logb_two_mul_self _ (by positivity), logb_two_mul_self _ hP0] at he
    linarith
  unfold localSizeLoss
  change lg m - lg P - 4 * lg l - _ ≤ _
  have hdfloor := logb_lt_natLog_succ d
  norm_num at hlogsize
  linarith only [hlogsize, hK', hh', hp', hdfloor]

private theorem coarse_upper {a m h p d g P : ℕ}
    (hm : 0 < m) (hL : 1 ≤ lg m) (hl : 1 ≤ lg (lg m)) (hlL : lg (lg m) ≤ lg m)
    (ha : 9 ≤ a) (hh : h ∈ primesInWindow (localSmallBase a m))
    (hp : p ∈ primesInWindow P) (hP₁ : (m : ℝ) / (2 * (lg m) ^ 6) < P)
    (hT : localFineCount m ≤ m) (hg : (g : ℝ) ≤ 2 * lg m) (hd : 0 < d)
    (hsize : d ≤ m / (h * p) + 1) :
    Nat.log 2 d < h ∧ (g : ℝ) * ((localFineWidth m : ℝ) / m) +
      (Nat.log 2 d : ℝ) * (1 / (localCoarseCount m : ℝ) +
        (localFineWidth m : ℝ) / m) < 1 := by
  let L := lg m
  let l := lg (lg m)
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hl₀ : 0 < l := by dsimp [l]; linarith
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp₀ : 0 < p := (mem_primesInWindow.mp hp).2.2.pos
  have hh₀ : 0 < h := (mem_primesInWindow.mp hh).2.2.pos
  have hP₀ : 0 < (P : ℝ) := lt_trans (by positivity) hP₁
  have hhp₀ : 0 < (h : ℝ) * p := by exact_mod_cast Nat.mul_pos hh₀ hp₀
  have hdiv : ((m / (h * p) : ℕ) : ℝ) ≤ m / ((h : ℝ) * p) := by
    apply (le_div_iff₀ hhp₀).mpr
    exact_mod_cast Nat.div_mul_le_self m (h * p)
  have hPd : (P : ℝ) ≤ (h : ℝ) * p := by
    exact_mod_cast (mem_primesInWindow.mp hp).1.le.trans (by
      simpa using Nat.mul_le_mul_right p (show 1 ≤ h by omega))
  have hd' : (d : ℝ) ≤ 4 * L ^ 6 := by
    have habs : (d : ℝ) ≤ ((m / (h * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hsize
    have hmP : (m : ℝ) / P ≤ 2 * L ^ 6 := by
      apply (div_le_iff₀ hP₀).mpr
      have h := (div_lt_iff₀ (show 0 < 2 * L ^ 6 by positivity)).mp hP₁
      simpa [mul_comm, L] using h.le
    have h₁ : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ hL
    linarith [div_le_div_of_nonneg_left hm₀.le hP₀ hPd]
  have hk := le_logb_natLog hd
  have hdk := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < d by exact_mod_cast hd) hd'
  rw [show (4 : ℝ) * L ^ 6 = 2 * (2 * L ^ 6) by ring,
    logb_two_mul_self _ (by positivity), logb_two_mul_self _ (by positivity),
    Real.logb_pow] at hdk
  have hk₈ : (Nat.log 2 d : ℝ) ≤ 8 * l := by
    change 1 ≤ l at hl
    change lg d ≤ 1 + (1 + (6 : ℝ) * l) at hdk
    linarith
  have hkpos : 0 ≤ (Nat.log 2 d : ℝ) := by positivity
  have hhL : 8 * l < (h : ℝ) := by
    have hhmax := (localSmallBase_bounds (a := a) hl).1
    have hhR : (localSmallBase a m : ℝ) < h := by exact_mod_cast (mem_primesInWindow.mp hh).1
    have haR : (9 : ℝ) ≤ a := by exact_mod_cast ha
    have hml := mul_le_mul_of_nonneg_right haR hl₀.le
    change (a : ℝ) * l ≤ (localSmallBase a m : ℝ) at hhmax
    linarith
  refine ⟨by exact_mod_cast hk₈.trans_lt hhL, ?_⟩
  have hw := localFineWidth_div_bound hL hT
  have hK := (localCoarseCount_bounds hl).1
  have hρ : 0 ≤ (localFineWidth m : ℝ) / m := by positivity
  have hKp : 0 < (localCoarseCount m : ℝ) := by
    change 800 * l ≤ (localCoarseCount m : ℝ) at hK
    linarith
  have huK : 1 / (localCoarseCount m : ℝ) ≤ 1 / (800 * l) := by
    exact one_div_le_one_div_of_le (by positivity) hK
  have hgBw : (g : ℝ) * ((localFineWidth m : ℝ) / m) ≤ 1 / 25 := by
    calc
      _ ≤ (2 * L) * (1 / (50 * L)) := by gcongr
      _ = _ := by field_simp; ring
  have hkK : (Nat.log 2 d : ℝ) * (1 / (localCoarseCount m : ℝ)) ≤ 1 / 100 := by
    calc
      _ ≤ (8 * l) * (1 / (800 * l)) := by gcongr
      _ = _ := by field_simp; ring
  have hkBw : (Nat.log 2 d : ℝ) * ((localFineWidth m : ℝ) / m) ≤ 4 / 25 := by
    have hkL : (Nat.log 2 d : ℝ) ≤ 8 * L := hk₈.trans (mul_le_mul_of_nonneg_left hlL (by norm_num))
    calc
      _ ≤ (8 * L) * (1 / (50 * L)) := by gcongr
      _ = _ := by field_simp; ring
  rw [mul_add]
  linarith


private noncomputable def sieveCoeff (a : ℕ) : ℝ :=
  128 * (101 : ℝ) ^ 3 * ((a : ℝ) + 1)

private theorem sieveCoeff_pos (a : ℕ) : 0 < sieveCoeff a := by
  unfold sieveCoeff
  positivity

private theorem sieve_budget {a m g P h : ℕ} (hm : 0 < m)
    (hL : 1 ≤ lg m) (hl : 1 ≤ lg (lg m)) (hlL : lg (lg m) ≤ lg m)
    (hB : localFineWidth m ≤ m) (hP : 1 < P)
    (hh : h ∈ primesInWindow (localSmallBase a m))
    (hP₁ : (m : ℝ) / (2 * (lg m) ^ 6) < P)
    (hP₂ : (P : ℝ) ≤ (m : ℝ) / (lg m) ^ 6)
    (hg : (g : ℝ) ≤ 2 * lg m)
    (hprime : (Real.log 2 / 2) * (P : ℝ) / Real.log P ≤ (primesInWindow P).card)
    (hpL : (lg m) ^ 12 ≤ 1 / (16 * sieveCoeff a) * m)
    (hlL' : lg (lg m) ≤ 1 / (128 * sieveCoeff a) * lg m) :
    2 * g * (localFineWidth m + (4 * P) ^ 2) *
      (8 * localFineCount m ^ 3 * h) < (primesInWindow P).card * m := by
  let L := lg m
  let l := lg (lg m)
  let S := sieveCoeff a
  have hLp : 0 < L := by dsimp [L]; linarith
  have hlp : 0 < l := by dsimp [l]; linarith
  have hSp : 0 < S := sieveCoeff_pos a
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hP' : (1 : ℝ) < P := by exact_mod_cast hP
  have hPp : 0 < (P : ℝ) := by linarith
  have hB' : (localFineWidth m : ℝ) ≤ m := by exact_mod_cast hB
  have hT := (localFineCount_bounds hL).2
  have hh' : (h : ℝ) ≤ 4 * (localSmallBase a m : ℝ) := by
    exact_mod_cast (mem_primesInWindow.mp hh).2.1
  have hhmax := mul_le_mul_of_nonneg_left (localSmallBase_bounds (a := a) hl).2
    (show (0 : ℝ) ≤ 4 by norm_num)
  have hh' : (h : ℝ) ≤ (4 * ((a : ℝ) + 1)) * l :=
    hh'.trans (by simpa [mul_assoc, l] using hhmax)
  have hL6 : 0 < L ^ 6 := by positivity
  have h1 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ hL
  have hPm : (P : ℝ) ≤ m := hP₂.trans (div_le_self hm'.le h1)
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlP : 0 < Real.log P := Real.log_pos hP'
  have hlm : Real.log m = Real.log 2 * L := by
    dsimp [L, Real.logb]
    field_simp
  have hcard : (P : ℝ) / (2 * L) ≤ (primesInWindow P).card := by
    have hlog := Real.log_le_log hPp hPm
    have hp := div_le_div_of_nonneg_left (show 0 ≤ Real.log 2 / 2 * (P : ℝ) by positivity)
      hlP hlog
    rw [hlm] at hp
    have heq : (Real.log 2 / 2) * (P : ℝ) / (Real.log 2 * L) = (P : ℝ) / (2 * L) := by
      field_simp
    rw [heq] at hp
    exact hp.trans hprime
  have hmP : (m : ℝ) / P ≤ 2 * L ^ 6 := by
    apply (div_le_iff₀ hPp).mpr
    have h := (div_lt_iff₀ (show 0 < 2 * L ^ 6 by positivity)).mp hP₁
    simpa [mul_comm, L] using h.le
  have hshape :
      2 * (g : ℝ) * ((localFineWidth m : ℝ) + (4 * (P : ℝ)) ^ 2) *
        (8 * (localFineCount m : ℝ) ^ 3 * (h : ℝ)) ≤
        S * L ^ 4 * l * ((m : ℝ) + 16 * (P : ℝ) ^ 2) := by
    calc
      _ ≤ 2 * (2 * L) * ((m : ℝ) + (4 * (P : ℝ)) ^ 2) *
          (8 * (101 * L) ^ 3 * ((4 * ((a : ℝ) + 1)) * l)) := by gcongr
      _ = _ := by dsimp [S, sieveCoeff]; ring
  have hquot : S * L ^ 4 * l * ((m : ℝ) + 16 * (P : ℝ) ^ 2) / P ≤
      2 * S * L ^ 10 * l + (16 * S * l * m) / L ^ 2 := by
    calc
      _ = S * L ^ 4 * l * ((m : ℝ) / P + 16 * (P : ℝ)) := by field_simp
      _ ≤ S * L ^ 4 * l * (2 * L ^ 6 + 16 * ((m : ℝ) / L ^ 6)) := by gcongr
      _ = _ := by field_simp
  have hterm1 : 2 * S * L ^ 10 * l ≤ (m : ℝ) / (8 * L) := by
    have hratio : 16 * S * L ^ 12 ≤ (m : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left hpL (show 0 ≤ 16 * S by positivity)
      have h₂ : 16 * S * (1 / (16 * S) * (m : ℝ)) = (m : ℝ) := by field_simp
      rwa [h₂] at h₁
    apply (le_div_iff₀ (show 0 < 8 * L by positivity)).mpr
    calc
      _ ≤ (2 * S * L ^ 10 * L) * (8 * L) := by gcongr
      _ = 16 * S * L ^ 12 := by ring
      _ ≤ _ := hratio
  have hterm2 : (16 * S * l * m) / L ^ 2 ≤ (m : ℝ) / (8 * L) := by
    calc
      _ ≤ (16 * S * (1 / (128 * S) * L) * m) / L ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have hsum : 2 * S * L ^ 10 * l + (16 * S * l * m) / L ^ 2 ≤ (m : ℝ) / (4 * L) := by
    have h := add_le_add hterm1 hterm2
    have he : (m : ℝ) / (8 * L) + m / (8 * L) = m / (4 * L) := by ring
    rwa [he] at h
  have hstrict : (m : ℝ) / (4 * L) < (P : ℝ) / (2 * L) * m / P := by
    have he : (P : ℝ) / (2 * L) * m / P = (m : ℝ) / (2 * L) := by field_simp
    rw [he]
    exact div_lt_div_of_pos_left hm' (by positivity) (by linarith)
  have hh' :
      (2 * (g : ℝ) * ((localFineWidth m : ℝ) + (4 * (P : ℝ)) ^ 2) *
        (8 * (localFineCount m : ℝ) ^ 3 * (h : ℝ))) / P <
        (((primesInWindow P).card : ℝ) * m) / P :=
    (div_le_div_of_nonneg_right hshape hPp.le).trans_lt
      ((hquot.trans hsum).trans_lt (hstrict.trans_le (by gcongr)))
  have hfin := (div_lt_div_iff_of_pos_right hPp).mp hh'
  exact_mod_cast hfin


/-- The local numerical bounds that are uniform in the large scale and the
choice of the labels. -/
structure LocalNumericBudget (a m g P : ℕ) (C : ℝ) : Prop where
  fine_pos : 0 < localFineCount m
  width_pos : 0 < localFineWidth m
  coarse_pos : 0 < localCoarseCount m
  small_pos : 0 < localSmallBase a m
  large_pos : 0 < P
  fine_cover : m ≤ localFineCount m * localFineWidth m
  small_nonempty : (primesInWindow (localSmallBase a m)).Nonempty
  large_nonempty : (primesInWindow P).Nonempty
  sieve : ∀ h ∈ primesInWindow (localSmallBase a m),
    2 * g * (localFineWidth m + (4 * P) ^ 2) * (8 * localFineCount m ^ 3 * h) <
      (primesInWindow P).card * m
  distinct_primes : ∀ h ∈ primesInWindow (localSmallBase a m), ∀ p ∈ primesInWindow P, h ≠ p
  coarse_budget : ∀ h ∈ primesInWindow (localSmallBase a m), ∀ p ∈ primesInWindow P, ∀ d, 0 < d →
    m ≤ 64 * (localCoarseCount m ^ 3 * h * p) * d → d ≤ m / (h * p) + 1 →
    Nat.log 2 d < h ∧
      (g : ℝ) * ((localFineWidth m : ℝ) / m) + (Nat.log 2 d : ℝ) *
        (1 / (localCoarseCount m : ℝ) + (localFineWidth m : ℝ) / m) < 1 ∧
      blockLowerBound m - C ≤ ((g + Nat.log 2 d : ℕ) : ℝ)

private theorem prime_window_nonempty_of_lower {P : ℕ} (hP : 1 < P)
    (hprime : (Real.log 2 / 2) * (P : ℝ) / Real.log P ≤ (primesInWindow P).card) :
    (primesInWindow P).Nonempty := by
  have hl : 0 < Real.log P := Real.log_pos (by exact_mod_cast hP)
  have hp : 0 < (P : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hP
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard := (show 0 < (Real.log 2 / 2) * (P : ℝ) / Real.log P by positivity).trans_le hprime
  exact Finset.card_pos.mp (by exact_mod_cast hcard)

theorem eventually_local_numeric_budgets (a : ℕ) (ha : 9 ≤ a) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ g P : ℕ, (m : ℝ) / (2 * (lg m) ^ 6) < P →
        (P : ℝ) ≤ (m : ℝ) / (lg m) ^ 6 → (g : ℝ) ≤ 2 * lg m →
        (1 / 3 : ℝ) * lg (lg m) - lg (lg (lg m)) - C ≤ (g : ℝ) - lg P →
        LocalNumericBudget a m g P (C + localSizeLoss a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 eventually_card_primesInWindow
  let F : ℝ := 8 * ((a : ℝ) + 1) + 2 * ((N : ℝ) + 2)
  have hF : 0 < F := by dsimp [F]; positivity
  have hA : 0 < a := by omega
  have hs := tendsto_localSmallBase a hA
  have hS := sieveCoeff_pos a
  filter_upwards [eventually_gt_atTop 0, tendsto_atTop.1 tendsto_localLog (1 : ℝ),
    tendsto_atTop.1 tendsto_localLogLog (1 : ℝ), eventually_localLogLog_le (ε := 1) one_pos,
    eventually_localFineWidth_le, eventually_localLog_pow_le 1 (ε := 1 / 101) (by norm_num),
    eventually_localLog_pow_le 7 (ε := 1 / F) (by positivity),
    eventually_localLog_pow_le 12 (ε := 1 / (16 * sieveCoeff a)) (by positivity),
    eventually_localLogLog_le (ε := 1 / (128 * sieveCoeff a)) (by positivity),
    hs.eventually eventually_card_primesInWindow, tendsto_atTop.1 hs 2]
    with m hm hL hl hlL hB hT₀ hP₀ hLpow hlittle hpH hH₂ g P hP₁ hP₂ hg hlabel
  let L := lg m
  let l := lg (lg m)
  have hLp : 0 < L := by dsimp [L]; linarith
  have hlp : 0 < l := by dsimp [l]; linarith
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hT : localFineCount m ≤ m := by
    have hu := (localFineCount_bounds hL).2
    simp only [pow_one] at hT₀
    have hh : (localFineCount m : ℝ) ≤ m := by linarith
    exact_mod_cast hh
  have hTpos : 0 < localFineCount m := by
    have hd := (localFineCount_bounds hL).1
    have hh : (0 : ℝ) < localFineCount m := by linarith
    exact_mod_cast hh
  have hKpos : 0 < localCoarseCount m := by
    have hd := (localCoarseCount_bounds hl).1
    have hh : (0 : ℝ) < localCoarseCount m := by linarith
    exact_mod_cast hh
  have hL7 : F * L ^ 7 ≤ (m : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left hP₀ hF.le
    have hi : F * (1 / F * (m : ℝ)) = (m : ℝ) := by field_simp
    rwa [hi] at hc
  have hP_F : F / 2 * L < (P : ℝ) := by
    refine lt_of_le_of_lt ?_ hP₁
    apply (le_div_iff₀ (show 0 < 2 * L ^ 6 by positivity)).mpr
    calc
      _ = F * L ^ 7 := by ring
      _ ≤ _ := hL7
  have hP_N : N ≤ P := by
    have hf : (N : ℝ) ≤ F / 2 := by
      dsimp [F]
      linarith [Nat.cast_nonneg (α := ℝ) a]
    have hf' : F / 2 ≤ F / 2 * L := by
      simpa using mul_le_mul_of_nonneg_left hL (show 0 ≤ F / 2 by positivity)
    have he := hf.trans (hf'.trans hP_F.le)
    exact_mod_cast he
  have hP_two : 1 < P := by
    have hf : (2 : ℝ) ≤ F / 2 := by
      dsimp [F]
      linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) N]
    have hf' : F / 2 ≤ F / 2 * L := by
      simpa using mul_le_mul_of_nonneg_left hL (show 0 ≤ F / 2 by positivity)
    have he : (1 : ℝ) < P := by linarith [hf.trans hf']
    exact_mod_cast he
  have hP_H : 4 * localSmallBase a m < P := by
    have hH := (localSmallBase_bounds (a := a) hl).2
    have h₄ := mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ 4 by norm_num)
    have hf : 4 * ((a : ℝ) + 1) ≤ F / 2 := by dsimp [F]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hfl := mul_le_mul_of_nonneg_right hf hlp.le
    have hlx := mul_le_mul_of_nonneg_left hlL (show 0 ≤ F / 2 by positivity)
    have he : (4 : ℝ) * (localSmallBase a m : ℝ) < P := by
      calc
        _ ≤ 4 * ((a : ℝ) + 1) * l := by simpa [mul_assoc, l] using h₄
        _ ≤ F / 2 * l := hfl
        _ ≤ F / 2 * L := by simpa [L, l] using hlx
        _ < _ := hP_F
    exact_mod_cast he
  have hPpos : 0 < P := by omega
  have hcount := hN P hP_N
  refine ⟨hTpos, by simp [localFineWidth], hKpos, by omega, hPpos,
    localFineWidth_mul_bound hTpos, prime_window_nonempty_of_lower (by omega) hpH,
    prime_window_nonempty_of_lower hP_two hcount, ?_, ?_, ?_⟩
  · intro h hh
    exact sieve_budget hm hL hl (by simpa using hlL) hB hP_two hh hP₁ hP₂ hg hcount hLpow hlittle
  · intro h hh p hp
    exact ((mem_primesInWindow.mp hh).2.1.trans_lt
      (hP_H.trans (mem_primesInWindow.mp hp).1)).ne
  · intro h hh p hp d hd hld hud
    obtain ⟨hk, hgeo⟩ := coarse_upper hm hL hl (by simpa using hlL) ha hh hp hP₁ hT hg hd hud
    refine ⟨hk, hgeo, ?_⟩
    have hsize := coarse_log_lower hm hl hh hp hPpos hd hld
    unfold blockLowerBound
    push_cast
    linarith only [hsize, hlabel]

end Erdos963
