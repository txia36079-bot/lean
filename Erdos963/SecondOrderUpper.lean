import Erdos963.Dimension
import Erdos.Problem963.IntegerModel

open Filter
open scoped BigOperators Asymptotics

namespace Erdos963

private def centeredSum (S T : Finset ℤ) : ℤ := 2 * T.sum id - S.sum id

/-- The squared centered subset sums have the same total energy as independent
sign choices. Inserting a new point pairs the two opposite choices of sign. -/
private theorem centeredSum_energy (S : Finset ℤ) :
    (∑ T ∈ S.powerset, (centeredSum S T : ℝ) ^ 2) =
      (2 : ℝ) ^ S.card * ∑ a ∈ S, (a : ℝ) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [centeredSum]
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have hpair (T : Finset ℤ) (hT : T ∈ S.powerset) :
        (centeredSum (insert a S) T : ℝ) ^ 2 +
          (centeredSum (insert a S) (insert a T) : ℝ) ^ 2 =
          2 * (centeredSum S T : ℝ) ^ 2 + 2 * (a : ℝ) ^ 2 := by
      have haT : a ∉ T := fun ha' => ha (Finset.mem_powerset.mp hT ha')
      simp only [centeredSum, Finset.sum_insert ha, Finset.sum_insert haT,
        id_eq, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
      ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.mul_sum, ih,
      Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow,
      Nat.cast_ofNat, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, pow_succ]
    ring

private theorem centeredSum_injOn {S : Finset ℤ} (hS : AddDissociated (S : Set ℤ)) :
    (S.powerset : Set (Finset ℤ)).InjOn (centeredSum S) := by
  intro T hT U hU h
  apply hS
  · exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hT)
  · exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hU)
  · change T.sum id = U.sum id
    unfold centeredSum at h
    omega

/-- Counting the centered subset sums in a bounded interval gives a
square-root factor in the upper bound. -/
private theorem pow_card_le_of_dissociated_on_interval {n : ℕ} (hn : 0 < n) {S : Finset ℤ}
    (hSpos : S.Nonempty) (hS : S ⊆ Finset.Icc (1 : ℤ) n)
    (hD : AddDissociated (S : Set ℤ)) :
    (2 : ℝ) ^ S.card ≤ 16 * n * Real.sqrt S.card := by
  classical
  let E : ℝ := (S.card : ℝ) * (n : ℝ) ^ 2
  let R : ℝ := 2 * (n : ℝ) * Real.sqrt S.card
  let Q := S.powerset
  let good := Q.filter (fun T => |(centeredSum S T : ℝ)| ≤ R)
  let bad := Q.filter (fun T => ¬ |(centeredSum S T : ℝ)| ≤ R)
  let r := ⌈R⌉₊
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos.card_pos
  have hroot : (1 : ℝ) ≤ Real.sqrt S.card := by
    simpa using Real.sqrt_le_sqrt hkR
  have hN : 1 ≤ (n : ℝ) * Real.sqrt S.card := one_le_mul_of_one_le_of_one_le hnR hroot
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hRsq : R ^ 2 = 4 * E := by
    dsimp [R, E]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hsumSq : (∑ a ∈ S, (a : ℝ) ^ 2) ≤ E := calc
    _ ≤ ∑ _a ∈ S, (n : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (hS ha)
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 0 ≤ a)
      have han : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha2
      exact pow_le_pow_left₀ ha0 han 2
    _ = E := by simp [E]
  have henergy : (∑ T ∈ Q, (centeredSum S T : ℝ) ^ 2) ≤ (Q.card : ℝ) * E := by
    rw [centeredSum_energy]
    simpa [Q, Finset.card_powerset] using
      mul_le_mul_of_nonneg_left hsumSq (by positivity : (0 : ℝ) ≤ 2 ^ S.card)
  have hbad : (bad.card : ℝ) * (4 * E) ≤ (Q.card : ℝ) * E := calc
    _ = ∑ _T ∈ bad, 4 * E := by simp
    _ ≤ ∑ T ∈ bad, (centeredSum S T : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro T hT
      have hh : R ≤ |(centeredSum S T : ℝ)| :=
        (lt_of_not_ge (Finset.mem_filter.mp hT).2).le
      rw [← hRsq, ← sq_abs (centeredSum S T : ℝ)]
      exact pow_le_pow_left₀ hR hh 2
    _ ≤ ∑ T ∈ Q, (centeredSum S T : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := henergy
  have hbcard : 4 * (bad.card : ℝ) ≤ (Q.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hE
    linarith [hbad]
  have hsplit : (good.card : ℝ) + (bad.card : ℝ) = (Q.card : ℝ) := by
    have hs : good.card + bad.card = Q.card :=
      Finset.card_filter_add_card_filter_not (s := Q) (p := fun T => |(centeredSum S T : ℝ)| ≤ R)
    exact_mod_cast hs
  have hhalf : (Q.card : ℝ) ≤ 2 * (good.card : ℝ) := by linarith
  have hgoodIcc : good.image (centeredSum S) ⊆ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
    intro z hz
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_Icc.mpr
    have hTR : |(centeredSum S T : ℝ)| ≤ (r : ℝ) :=
      (Finset.mem_filter.mp hT).2.trans (Nat.le_ceil _)
    exact abs_le.mp (by exact_mod_cast hTR : |centeredSum S T| ≤ (r : ℤ))
  have hcount : good.card ≤ 2 * r + 1 := by
    have hcard : (good.image (centeredSum S)).card = good.card :=
      Finset.card_image_of_injOn ((centeredSum_injOn hD).mono (Finset.filter_subset _ _))
    rw [← hcard]
    have hIcc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
      rw [Int.card_Icc]
      omega
    exact (Finset.card_le_card hgoodIcc).trans hIcc.le
  have hcountR : (good.card : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hcount
  have hr : (r : ℝ) < R + 1 := Nat.ceil_lt_add_one hR
  have hQ : (Q.card : ℝ) = 2 ^ S.card := by simp [Q, Finset.card_powerset]
  rw [← hQ]
  dsimp [R] at hr
  linarith

/-- The interval of positive integers gives the matching upper bound, with
the coefficient one half at second order. -/
theorem erdos963_second_order_upper_bound :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      (f n : ℝ) ≤ Real.logb 2 n + (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 n) + C := by
  classical
  refine ⟨5, 256, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb : (1 : ℝ) < 2 := by norm_num
  let U : Finset ℤ := Finset.Icc 1 (n : ℤ)
  let i : ℤ → ℝ := fun a => a
  have hi : Function.Injective i := Int.cast_injective
  let A := U.image i
  have hUcard : U.card = n := by simp [U]
  have hA : A.card = n := (Finset.card_image_of_injective _ hi).trans hUcard
  obtain ⟨B, hB, hBdim, hBd⟩ := exists_dissociated_card_f A
  obtain ⟨S, hS, hSB⟩ := Finset.subset_image_iff.mp hB
  have hSdim : (f n : ℝ) ≤ (S.card : ℝ) := by
    rw [hA, ← hSB, Finset.card_image_of_injective _ hi] at hBdim
    exact_mod_cast hBdim
  let L := Real.logb 2 n
  have hL8 : 8 ≤ L := by
    have hN : (2 : ℝ) ^ (8 : ℕ) ≤ n := by
      norm_num
      exact_mod_cast hn
    have h := Real.logb_le_logb_of_le hb (by positivity : (0 : ℝ) < 2 ^ (8 : ℕ)) hN
    simpa [L, Real.logb_pow, Real.logb_self_eq_one hb] using h
  have hLpos : 0 < L := by linarith
  have hLL : 0 ≤ Real.logb 2 L := Real.logb_nonneg hb (by linarith)
  change (f n : ℝ) ≤ L + 1 / 2 * Real.logb 2 L + 5
  by_cases hSpos : S.Nonempty
  · have hSd : AddDissociated (S : Set ℤ) := by
      have hd := Erdos.Problem963.addDissociated_image_of_subset_sum_reflection i id
        hi Function.injective_id (fun X Y => by
          change (∑ a ∈ X, (a : ℝ)) = (∑ a ∈ Y, (a : ℝ)) ↔
            (∑ a ∈ X, a) = ∑ a ∈ Y, a
          have hcast (T : Finset ℤ) :
              ((∑ a ∈ T, a : ℤ) : ℝ) = ∑ a ∈ T, (a : ℝ) := Int.cast_sum T id
          rw [← hcast X, ← hcast Y, Int.cast_inj]) S (by simpa [hSB] using hBd)
      simpa using hd
    have hpow := pow_card_le_of_dissociated_on_interval (by omega : 0 < n) hSpos hS hSd
    let k : ℝ := S.card
    have hk : 0 < k := by dsimp [k]; exact_mod_cast hSpos.card_pos
    have hkN : k ≤ (n : ℝ) := by dsimp [k]; exact_mod_cast (Finset.card_le_card hS).trans hUcard.le
    have hsqrt : Real.logb 2 (Real.sqrt k) = (1 / 2 : ℝ) * Real.logb 2 k := by
      rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hk]
    have h16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one hb]
      norm_num
    have hlog := Real.logb_le_logb_of_le hb
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card) hpow
    change _ ≤ Real.logb 2 (16 * (n : ℝ) * Real.sqrt k) at hlog
    rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one,
      Real.logb_mul (by positivity) (Real.sqrt_pos.2 hk).ne',
      Real.logb_mul (by norm_num) hnpos.ne', h16, hsqrt] at hlog
    change k ≤ 4 + L + (1 / 2 : ℝ) * Real.logb 2 k at hlog
    have hlogKN : Real.logb 2 k ≤ L := Real.logb_le_logb_of_le hb hk hkN
    have hkL : k ≤ 2 * L := by linarith
    have hlogKL := Real.logb_le_logb_of_le hb hk hkL
    rw [Real.logb_mul (by norm_num) hLpos.ne', Real.logb_self_eq_one hb] at hlogKL
    change (f n : ℝ) ≤ k at hSdim
    linarith
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSpos
    simp [hS0] at hSdim
    rw [hSdim]
    norm_num
    linarith

/-- Together with the manuscript's lower bound, the interval upper bound
determines the order of the second term. -/
theorem second_order_theta_of_theorem13 (h : Theorem13) :
    (fun n : ℕ => (f n : ℝ) - Real.logb 2 n) =Θ[atTop]
      (fun n : ℕ => Real.logb 2 (Real.logb 2 n)) := by
  obtain ⟨Cl, Nl, hl⟩ := theorem13_iff_dimension_lower_bound.mp h
  obtain ⟨Cu, Nu, hu⟩ := erdos963_second_order_upper_bound
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos hb
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := (Real.tendsto_logb_atTop hb).comp hn
  have hM := (Real.tendsto_logb_atTop hb).comp hL
  have hslow := hM.eventually (Real.isLittleO_log_id_atTop.bound
    (c := Real.log 2 / 36) (by positivity))
  have hbounds : ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.logb 2 (Real.logb 2 n) ∧
        Real.logb 2 (Real.logb 2 n) / 12 ≤ (f n : ℝ) - Real.logb 2 n ∧
        (f n : ℝ) - Real.logb 2 n ≤ Real.logb 2 (Real.logb 2 n) := by
    filter_upwards [eventually_ge_atTop Nl, eventually_ge_atTop Nu,
      tendsto_atTop.1 hM (max 1 (max (12 * Cl) (2 * Cu))), hslow] with n hNl hNu hMn hsmall
    let L := Real.logb 2 n
    let M := Real.logb 2 L
    change max 1 (max (12 * Cl) (2 * Cu)) ≤ M at hMn
    have hM0 : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans ((le_max_left _ _).trans hMn)
    have hMl : 12 * Cl ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hMn)
    have hMu : 2 * Cu ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hMn)
    have hlog : Real.logb 2 M ≤ M / 36 := by
      unfold Real.logb
      have hs : |Real.log M| ≤ Real.log 2 / 36 * M := by
        change ‖Real.log M‖ ≤ (Real.log 2 / 36) * ‖M‖ at hsmall
        simpa [Real.norm_eq_abs, abs_of_nonneg hM0] using hsmall
      apply (div_le_iff₀ hlog2).mpr
      calc
        Real.log M ≤ |Real.log M| := le_abs_self _
        _ ≤ Real.log 2 / 36 * M := hs
        _ = M / 36 * Real.log 2 := by ring
    have hlo := hl n hNl
    have hhi := hu n hNu
    change L + 1 / 3 * M - 6 * Real.logb 2 M - Cl ≤ (f n : ℝ) at hlo
    change (f n : ℝ) ≤ L + 1 / 2 * M + Cu at hhi
    change 0 ≤ M ∧ M / 12 ≤ (f n : ℝ) - L ∧ (f n : ℝ) - L ≤ M
    exact ⟨hM0, by linarith, by linarith⟩
  constructor
  · refine Asymptotics.IsBigO.of_bound 1 (hbounds.mono fun n ⟨hM, hl, hu⟩ => ?_)
    have h0 : 0 ≤ (f n : ℝ) - Real.logb 2 n := by linarith
    simpa [Real.norm_eq_abs, abs_of_nonneg hM, abs_of_nonneg h0] using hu
  · refine Asymptotics.IsBigO.of_bound 12 (hbounds.mono fun n ⟨hM, hl, hu⟩ => ?_)
    have h0 : 0 ≤ (f n : ℝ) - Real.logb 2 n := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM, abs_of_nonneg h0]
    linarith

end Erdos963
