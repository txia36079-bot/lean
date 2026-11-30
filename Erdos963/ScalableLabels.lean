import Erdos963.SeedBudget

open Filter
open scoped BigOperators

namespace Erdos963

private theorem lb_two : Real.logb 2 (2 : ℝ) = 1 :=
  Real.logb_self_eq_one (by norm_num)

private theorem lb_pow_two (j : ℕ) : Real.logb 2 ((2 : ℝ) ^ j) = j := by
  rw [Real.logb_pow, lb_two, mul_one]

private theorem graphSize_le_three_cube (k : ℕ) :
    Erdos1b.graphSize k ≤ 3 * (k + 2) ^ 3 := by
  have hrow := Erdos1b.halfRows_le_square k
  have hmul := Nat.mul_le_mul hrow (show k + 1 ≤ k + 2 by omega)
  have hcube : 1 ≤ (k + 2) ^ 3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  unfold Erdos1b.graphSize
  nlinarith [hmul]

private theorem exists_reflected_width {L : ℝ} (hL : 256 ≤ L) :
    ∃ k : ℕ, ((k : ℝ) + 2) ^ 3 ≤ L / 32 ∧ L < 256 * ((k : ℝ) + 2) ^ 3 := by
  let B : ℕ := ⌊L / 32⌋₊
  let j := Nat.log 8 B
  have hB : 8 ≤ B := Nat.le_floor (by linarith : (8 : ℝ) ≤ L / 32)
  have hj : 1 ≤ j := Nat.le_log_of_pow_le (by decide) (by simpa using hB)
  have hK : 2 ≤ (2 : ℕ) ^ j := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  let k := (2 : ℕ) ^ j - 2
  have hk : k + 2 = (2 : ℕ) ^ j := Nat.sub_add_cancel hK
  have hkR : (k : ℝ) + 2 = (2 : ℝ) ^ j := by exact_mod_cast hk
  have hjlo : (8 : ℕ) ^ j ≤ B := Nat.pow_log_le_self 8 (by omega : B ≠ 0)
  have hjhi : B < (8 : ℕ) ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hBfloor : (B : ℝ) ≤ L / 32 := Nat.floor_le (by linarith)
  have hBlt : L / 32 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : (8 : ℝ) ^ j ≤ (B : ℝ) := by exact_mod_cast hjlo
  have hhi : (B : ℝ) + 1 ≤ (8 : ℝ) ^ (j + 1) := by exact_mod_cast (show B + 1 ≤ 8 ^ (j + 1) by omega)
  have hcube : ((k : ℝ) + 2) ^ 3 = (8 : ℝ) ^ j := by
    rw [hkR, ← pow_mul, Nat.mul_comm j 3, pow_mul]
    norm_num
  refine ⟨k, ?_, ?_⟩
  · rw [hcube]
    exact hlo.trans hBfloor
  · rw [pow_succ] at hhi
    rw [hcube]
    linarith [hBlt.trans_le hhi]

private theorem eventually_label_input :
    ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 256 ≤ Real.logb 2 m ∧
      Real.logb 2 (Real.logb 2 m) ≤ Real.logb 2 m / 16 := by
  have hlog : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hsmall := hlog.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).bound
    (c := 1 / 16) (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [eventually_ge_atTop 1, tendsto_atTop.mp hlog 256, hsmall] with m hm hL hsmall'
  refine ⟨hm, hL, ?_⟩
  have hLpos : 0 ≤ Real.logb 2 (m : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg hLpos] at hsmall'
  linarith [(le_abs_self (Real.logb 2 (Real.logb 2 (m : ℝ)))).trans hsmall']

/-- Lemma 5.1. The balanced-label construction can reach each sufficiently
large prescribed sum scale, while preserving the cube-root saving. -/
theorem exists_scalable_labels :
    ∃ C : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ (g P : ℕ) (v : Fin g → ℕ),
        0 < g ∧ P = 1 + (∑ i, v i) ∧
        (m : ℝ) / (2 * (Real.logb 2 m) ^ 6) < (P : ℝ) ∧
        (P : ℝ) ≤ (m : ℝ) / (Real.logb 2 m) ^ 6 ∧
        (g : ℝ) ≤ 2 * Real.logb 2 m ∧
        (1 / 3 : ℝ) * Real.logb 2 (Real.logb 2 m) -
          Real.logb 2 (Real.logb 2 (Real.logb 2 m)) - C ≤
          (g : ℝ) - Real.logb 2 P ∧
        (∀ p : ℕ, P ≤ p → Erdos1.BalancedModular p v) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_label_input
  refine ⟨8, N, ?_⟩
  intro m hm
  obtain ⟨hm1, hL, hsmall⟩ := hN m hm
  let L := Real.logb 2 (m : ℝ)
  let ell := Real.logb 2 L
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hLone : 1 ≤ L := by dsimp [L]; linarith
  have hell : 1 ≤ ell := by
    dsimp [ell]
    rw [← lb_two]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by dsimp [L]; linarith)
  have hellpos : 0 < ell := by linarith
  obtain ⟨k, hklo, hkhi⟩ := exists_reflected_width hL
  let K := (k : ℝ) + 2
  let r := Erdos1b.graphSize k
  let q := Erdos1b.modulus k
  let t := Nat.clog 2 r
  let s := (t : ℝ) + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hKtwo : 2 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr0 : 0 < r := Erdos1b.graphSize_pos k
  have hq0 : 0 < q := Erdos1b.modulus_pos k
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr0
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hs : 0 < s := by dsimp [s]; positivity
  have hraph : (r : ℝ) ≤ 3 * K ^ 3 := by
    dsimp [r, K]
    exact_mod_cast graphSize_le_three_cube k
  have hrL : (r : ℝ) ≤ L / 8 := by change K ^ 3 ≤ L / 32 at hklo; linarith
  have ht_le_r : t ≤ r := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := r)).le
  have htR : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht_le_r
  have hrlog : Real.logb 2 (r : ℝ) ≤ ell :=
    Real.logb_le_logb_of_le (by norm_num) hrR (by linarith)
  have hrtlog : Real.logb 2 (r : ℝ) ≤ (t : ℝ) := by
    have hpow : (r : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) r
    simpa only [lb_pow_two] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hrR hpow
  have hsL : s ≤ 2 * L := by
    dsimp [s]
    linarith [htR]
  have hs_ell : s ≤ 3 * ell := by
    have hrnon : 0 ≤ Real.logb 2 (r : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ r by omega))
    have hceil : ⌈Real.logb 2 (r : ℝ)⌉₊ = t := by simpa [t] using Real.natCeil_logb_natCast 2 r
    have htlt := Nat.ceil_lt_add_one hrnon
    rw [hceil] at htlt
    dsimp [s]
    linarith
  have hKlog : ell ≤ 8 + 3 * Real.logb 2 K := by
    have hw : L ≤ (2 : ℝ) ^ (8 : ℕ) * K ^ 3 := by norm_num; exact hkhi.le
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hLpos hw
    rw [Real.logb_mul (by positivity : ((2 : ℝ) ^ (8 : ℕ)) ≠ 0) (pow_ne_zero _ hKpos.ne'),
      lb_pow_two, Real.logb_pow] at h
    simpa [ell] using h
  have hslog : Real.logb 2 s ≤ 2 + Real.logb 2 ell := by
    have hw : s ≤ (2 : ℝ) ^ (2 : ℕ) * ell := by norm_num; linarith
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs hw
    rwa [Real.logb_mul (by positivity : ((2 : ℝ) ^ (2 : ℕ)) ≠ 0) hellpos.ne',
      lb_pow_two] at h
  have hslogL : Real.logb 2 s ≤ 1 + ell := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs hsL
    rwa [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hLpos.ne', lb_two] at h
  have hqbound : (q : ℝ) / 2 ^ r ≤ 3 / (2 * K) := (Erdos1b.modulus_bound k).le
  have hq_simple : Real.logb 2 (q : ℝ) ≤ (r : ℝ) := by
    have hdiv : (3 : ℝ) / (2 * K) ≤ 1 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    have hp : (q : ℝ) ≤ (2 : ℝ) ^ r := by
      have h := (div_le_iff₀ (show 0 < (2 : ℝ) ^ r by positivity)).1 (hqbound.trans hdiv)
      simpa only [one_mul] using h
    simpa only [lb_pow_two] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hqR hp
  have hqlog : Real.logb 2 (q : ℝ) ≤ (r : ℝ) + 1 - Real.logb 2 K := by
    have hdiv : (3 : ℝ) / (2 * K) ≤ 2 / K := by
      apply (div_le_div_iff₀ (by positivity) hKpos).2
      linarith
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (div_pos hqR (by positivity)) (hqbound.trans hdiv)
    rw [Real.logb_div hqR.ne' (by positivity), lb_pow_two,
      Real.logb_div (by norm_num : (2 : ℝ) ≠ 0) hKpos.ne', lb_two] at h
    linarith
  obtain ⟨u, hu, hupos, hweight⟩ := exists_reflected_seed k
  let W : ℤ := 1 + ∑ i, u i
  have hW : 1 ≤ W := by
    dsimp [W]
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hupos i)
    omega
  have hWR : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hWRbound : (W : ℝ) ≤ ((2 : ℝ) ^ (2 : ℕ)) * s * q * r := by
    norm_num
    dsimp [W, s, q, r, t]
    exact_mod_cast hweight
  have hWlog : Real.logb 2 (W : ℝ) ≤
      2 + Real.logb 2 s + Real.logb 2 (q : ℝ) + Real.logb 2 (r : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hWR hWRbound
    rw [Real.logb_mul (by positivity) hrR.ne', Real.logb_mul (by positivity) hqR.ne',
      Real.logb_mul (by positivity) hs.ne', lb_pow_two] at h
    exact h
  have hgain : (1 / 3 : ℝ) * ell - Real.logb 2 ell - 8 ≤
      (r : ℝ) + (t : ℝ) - Real.logb 2 (W : ℝ) := by
    linarith only [hKlog, hslog, hqlog, hWlog, hrtlog]
  let U := (m : ℝ) / L ^ 6
  have hU : 0 < U := div_pos hmpos (by positivity)
  have hlogU : Real.logb 2 U = L - 6 * ell := by
    dsimp [U, ell]
    rw [Real.logb_div hmpos.ne' (pow_ne_zero _ hLpos.ne'), Real.logb_pow]
    norm_num [L]
  have hWle : (W : ℝ) ≤ U := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hWR hU).mp
    rw [hlogU]
    have hsmall' : ell ≤ L / 16 := hsmall
    linarith only [hWlog, hslogL, hq_simple, hrlog, hrL, hsmall', show 256 ≤ L from hL]
  let M : ℕ := ⌊U⌋₊
  have hWM : W ≤ (M : ℤ) := by
    have hcast : (W.toNat : ℤ) = W := Int.toNat_of_nonneg (by omega)
    rw [← hcast]
    have h' : (W.toNat : ℝ) ≤ U := by
      rwa [← Int.cast_natCast, hcast]
    exact_mod_cast (Nat.le_floor h' : W.toNat ≤ M)
  obtain ⟨d, w, hw, hwpos, hwweight, hwle, hwlt⟩ :=
    exists_doubleLabels_in_budget hu hupos hWM
  let g := r + t + d
  let v : Fin g → ℕ := fun i => (w i).toNat
  let P := 1 + ∑ i, v i
  have hvc (i : Fin g) : (v i : ℤ) = w i := Int.toNat_of_nonneg (hwpos i)
  have hPint : (P : ℤ) = 1 + (∑ i, w i) := by
    simp only [P, Nat.cast_add, Nat.cast_one, Nat.cast_sum, hvc]
    rfl
  have hPreal : (P : ℝ) = (2 : ℝ) ^ d * (W : ℝ) := by
    exact_mod_cast hPint.trans hwweight
  have hPupper : (P : ℝ) ≤ U := by
    have hP'M : (P : ℤ) ≤ (M : ℤ) := by rw [hPint]; exact hwle
    have hPM : P ≤ M := by exact_mod_cast hP'M
    exact (by exact_mod_cast hPM : (P : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hU.le)
  have hPlower : (m : ℝ) / (2 * L ^ 6) < (P : ℝ) := by
    have hMP : M < 2 * P := by
      have h : (M : ℤ) < 2 * (P : ℤ) := by rw [hPint]; exact hwlt
      exact_mod_cast h
    have hcast : (M : ℝ) + 1 ≤ 2 * (P : ℝ) := by
      exact_mod_cast (show M + 1 ≤ 2 * P by omega)
    have hfloor := Nat.lt_floor_add_one U
    change U < (M : ℝ) + 1 at hfloor
    have hhalf : (m : ℝ) / (2 * L ^ 6) = U / 2 := by dsimp [U]; ring
    rw [hhalf]
    linarith [hfloor.trans_le hcast]
  have hPlog : Real.logb 2 (P : ℝ) = (d : ℝ) + Real.logb 2 (W : ℝ) := by
    rw [hPreal, Real.logb_mul (by positivity) hWR.ne', lb_pow_two]
  have hdL : (d : ℝ) ≤ L := by
    have hPsmall : (P : ℝ) ≤ (m : ℝ) := by
      refine hPupper.trans ?_
      dsimp [U]
      have hpow : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ hLone
      exact div_le_self hmpos.le hpow
    have hPpos : 0 < (P : ℝ) := by dsimp [P]; positivity
    have hPl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hPpos hPsmall
    rw [hPlog] at hPl
    have hW0 : 0 ≤ Real.logb 2 (W : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hW)
    change (d : ℝ) + Real.logb 2 (W : ℝ) ≤ L at hPl
    linarith
  refine ⟨g, P, v, by dsimp [g]; omega, rfl, hPlower, hPupper, ?_, ?_, ?_⟩
  · change (g : ℝ) ≤ 2 * L
    calc
      (g : ℝ) = (r : ℝ) + (t : ℝ) + (d : ℝ) := by simp [g]
      _ ≤ 2 * L := by linarith
  · change (1 / 3 : ℝ) * ell - Real.logb 2 ell - 8 ≤ (g : ℝ) - Real.logb 2 (P : ℝ)
    have hgR : (g : ℝ) = (r : ℝ) + (t : ℝ) + (d : ℝ) := by simp [g]
    rw [hgR, hPlog]
    linarith
  · intro p hp
    apply balancedModular_of_affineDissociated
    · simpa only [hvc] using hw
    · dsimp [P] at hp
      omega

end Erdos963
