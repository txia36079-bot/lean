import Erdos963.CyclicElimination
import Erdos963.DispersionCircle

open MeasureTheory
open scoped BigOperators

namespace Erdos963

/-- A formulation of the circle occupancy estimate sufficient for the
dispersion argument. -/
def CircleHittingEstimate : Prop :=
  ∀ (S : Finset ℕ), S.Nonempty → (∀ a ∈ S, 0 < a) →
    ∀ (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ),
      (∀ j, 0 < p j) → (∀ j, p j ≤ 1) → (∀ j k, p j ≤ 2 * p k) →
      volume.real (missed S c p) ≤ 64 / Real.sqrt ((S.card : ℝ) * ∏ j, p j)

noncomputable def dispersionLowLength (h : ℕ) (i : Fin h) (j : Fin 3) : ℝ :=
  2 * cyclicEta h 1 i.val / cyclicMod i.val j

noncomputable def dispersionLowCenter (i : ℕ) (j : Fin 3) : UnitAddCircle :=
  (((cyclicResid i j : ℝ) / cyclicMod i j : ℝ) : UnitAddCircle)

noncomputable def dispersionTerminalLength (h : ℕ) (j : Fin 3) : ℝ :=
  1 / (128 * (cyclicScale h j : ℝ))

def dispersionLowMultiplier (h : ℕ) (i : Fin h) (j : Fin 3) : ℕ :=
  cyclicScale h j / cyclicMod i.val j

noncomputable def dispersionLowMissed (P : Finset ℕ) (h : ℕ) (i : Fin h) :
    Set (Fin 3 → UnitAddCircle) :=
  (fun θ j => dispersionLowMultiplier h i j • θ j) ⁻¹'
    missed P (dispersionLowCenter i.val) (dispersionLowLength h i)

noncomputable def dispersionTerminalMissed (S : Finset ℕ) (h : ℕ) :
    Set (Fin 3 → UnitAddCircle) :=
  missed S (fun _ => 0) (dispersionTerminalLength h)

theorem dispersionLowMultiplier_mul (h : ℕ) (i : Fin h) (j : Fin 3) :
    dispersionLowMultiplier h i j * cyclicMod i.val j = cyclicScale h j := by
  exact Nat.div_mul_cancel (cyclicMod_dvd_scale i.val h j i.isLt)

private theorem dispersionLowMultiplier_pos (h : ℕ) (i : Fin h) (j : Fin 3) :
    0 < dispersionLowMultiplier h i j := by
  have hmul := dispersionLowMultiplier_mul h i j
  by_contra! hn
  have hz : dispersionLowMultiplier h i j = 0 := Nat.eq_zero_of_le_zero hn
  rw [hz, zero_mul] at hmul
  exact (cyclicScale_pos _ _).ne' hmul.symm

private theorem ratio_lengths {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1)
    (b : Fin 3 → ℕ) (hb : ∀ j, 0 < b j) (hble : ∀ j k, b j ≤ 2 * b k) :
    (∀ j, 0 < a / (b j : ℝ)) ∧ (∀ j, a / (b j : ℝ) ≤ 1) ∧
      (∀ j k, a / (b j : ℝ) ≤ 2 * (a / (b k : ℝ))) := by
  have hbR j : 0 < (b j : ℝ) := by exact_mod_cast hb j
  refine ⟨fun j => div_pos ha (hbR j), ?_, ?_⟩
  · intro j
    have hb1 : (1 : ℝ) ≤ b j := by exact_mod_cast hb j
    exact (div_le_self ha.le hb1).trans h1
  · intro j k
    have h : (b k : ℝ) ≤ 2 * (b j : ℝ) := by exact_mod_cast hble k j
    have h' := div_le_div_of_nonneg_left ha.le (div_pos (hbR k) (by norm_num : (0 : ℝ) < 2))
      (show (b k : ℝ) / 2 ≤ b j by linarith)
    convert h' using 1
    field_simp

private theorem low_scale_eq (h : ℕ) (i : Fin h) :
    2 * cyclicEta h 1 i.val = 1 / (2 : ℝ) ^ (4 + (h - 1 - i.val) / 6) := by
  unfold cyclicEta
  rw [show 5 + (h - 1 - i.val) / 6 = 4 + (h - 1 - i.val) / 6 + 1 by omega, pow_succ]
  field_simp

private theorem low_lengths (h : ℕ) (i : Fin h) :
    (∀ j, 0 < dispersionLowLength h i j) ∧ (∀ j, dispersionLowLength h i j ≤ 1) ∧
      (∀ j k, dispersionLowLength h i j ≤ 2 * dispersionLowLength h i k) := by
  apply ratio_lengths _ _ (fun j => cyclicMod i.val j)
    (cyclicMod_pos i.val) (cyclicMod_le_two_mul i.val)
  · rw [low_scale_eq]
    positivity
  · rw [low_scale_eq]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

private theorem terminal_lengths {h : ℕ} (hh : 0 < h) :
    (∀ j, 0 < dispersionTerminalLength h j) ∧ (∀ j, dispersionTerminalLength h j ≤ 1) ∧
      (∀ j k, dispersionTerminalLength h j ≤ 2 * dispersionTerminalLength h k) := by
  have heq (j : Fin 3) : dispersionTerminalLength h j = (1 / 128 : ℝ) / (cyclicScale h j : ℝ) := by
    unfold dispersionTerminalLength
    rw [div_div]
  simp only [heq]
  refine ratio_lengths (by norm_num) (by norm_num) _ (cyclicScale_pos h) ?_
  intro j k
  have hb := cyclicMod_le_two_mul (h - 1) j k
  change cyclicScale (h - 1 + 1) j ≤ 2 * cyclicScale (h - 1 + 1) k at hb
  rwa [Nat.sub_add_cancel (by omega)] at hb

private theorem low_length_product (h : ℕ) (i : Fin h) :
    (∏ j, dispersionLowLength h i j) =
      1 / (2 : ℝ) ^ (3 * (4 + (h - 1 - i.val) / 6) + (i.val + 1)) := by
  simp only [dispersionLowLength, low_scale_eq]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, cyclicMod_prod, Nat.cast_pow,
    Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_pow, one_pow, ← pow_mul, div_div, ← pow_add]
  congr 1
  congr 1
  omega

private theorem terminal_length_product (h : ℕ) :
    (∏ j, dispersionTerminalLength h j) = 1 / (2 : ℝ) ^ (21 + h) := by
  simp only [dispersionTerminalLength]
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib, ← Nat.cast_prod,
    cyclicScale_prod, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [pow_add]
  norm_num

private theorem sqrt_lower_two_pow {w : ℝ} {n : ℕ} (hw : (2 : ℝ) ^ (2 * n) ≤ w) :
    (2 : ℝ) ^ n ≤ Real.sqrt w := by
  have h0 : 0 ≤ w := (by positivity : 0 ≤ (2 : ℝ) ^ (2 * n)).trans hw
  apply (Real.le_sqrt (by positivity) h0).2
  simpa only [← pow_mul, mul_comm n 2] using hw

private theorem low_numeric_budget {N h : ℕ} (i : Fin h) (hn : 2 ^ (h + 63) ≤ N) :
    64 / Real.sqrt ((N : ℝ) * ∏ j, dispersionLowLength h i j) ≤
      (1 / (2 : ℝ) ^ 19) * (1 / (2 : ℝ) ^ ((h - 1 - i.val) / 6)) := by
  let q := (h - 1 - i.val) / 6
  have hq : 6 * q ≤ h - 1 - i.val := Nat.mul_div_le _ _
  have hpow : 2 * (25 + q) + (3 * (4 + q) + (i.val + 1)) ≤ h + 63 := by
    have := i.isLt
    omega
  have hw : (2 : ℝ) ^ (2 * (25 + q)) ≤ (N : ℝ) * ∏ j, dispersionLowLength h i j := by
    rw [low_length_product, mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_add]
    have hN : (2 : ℝ) ^ (h + 63) ≤ N := by exact_mod_cast hn
    exact (pow_le_pow_right₀ (by norm_num) hpow).trans hN
  have hsqrt := sqrt_lower_two_pow hw
  calc
    _ ≤ 64 / (2 : ℝ) ^ (25 + q) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
    _ = _ := by
      rw [pow_add]
      change (64 : ℝ) / (2 ^ (25 : ℕ) * 2 ^ q) = (1 / 2 ^ 19) * (1 / 2 ^ q)
      field_simp
      norm_num

private theorem terminal_numeric_budget {s h : ℕ} (hs : 2 ^ (h + 51) ≤ s) :
    64 / Real.sqrt ((s : ℝ) * ∏ j, dispersionTerminalLength h j) ≤ 1 / 512 := by
  have hw : (2 : ℝ) ^ (2 * 15 : ℕ) ≤ (s : ℝ) * ∏ j, dispersionTerminalLength h j := by
    rw [terminal_length_product, mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_add, show (2 * 15 : ℕ) + (21 + h) = h + 51 by omega]
    exact_mod_cast hs
  have hsqrt := sqrt_lower_two_pow hw
  exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 64) (by positivity) hsqrt).trans_eq (by norm_num)

theorem dispersionLowMissed_budget (H : CircleHittingEstimate) (P : Finset ℕ)
    (hP : P.Nonempty) (hpos : ∀ a ∈ P, 0 < a) {h : ℕ} (i : Fin h)
    (hn : 2 ^ (h + 63) ≤ P.card) :
    volume.real (dispersionLowMissed P h i) ≤
      (1 / (2 : ℝ) ^ 19) * (1 / (2 : ℝ) ^ ((h - 1 - i.val) / 6)) := by
  obtain ⟨hp, hp1, hratio⟩ := low_lengths h i
  rw [dispersionLowMissed, missed_preimage_measure _ _ _ _ (dispersionLowMultiplier_pos h i)]
  exact (H P hP hpos _ _ hp hp1 hratio).trans (low_numeric_budget i hn)

theorem dispersionTerminalMissed_budget (H : CircleHittingEstimate) (S : Finset ℕ)
    (hpos : ∀ a ∈ S, 0 < a) {h : ℕ} (hh : 0 < h)
    (hs : 2 ^ (h + 51) ≤ S.card) :
    volume.real (dispersionTerminalMissed S h) ≤ 1 / 512 := by
  have hnon : S.Nonempty := Finset.card_pos.mp ((by positivity : 0 < 2 ^ (h + 51)).trans_le hs)
  obtain ⟨hp, hp1, hratio⟩ := terminal_lengths hh
  exact (H S hnon hpos _ _ hp hp1 hratio).trans (terminal_numeric_budget hs)

/-- At least one frequency vector hits all of the low and terminal roles. -/
theorem exists_dispersion_frequencies (H : CircleHittingEstimate)
    {P : Finset ℕ} (hP : P.Nonempty) (hpos : ∀ a ∈ P, 0 < a) {h : ℕ} (hh : 0 < h)
    (hn : 2 ^ (h + 63) ≤ P.card) (L : Fin 64 → Finset ℕ)
    (hL : ∀ r, L r ⊆ P) (hs : ∀ r, 2 ^ (h + 51) ≤ (L r).card) :
    ∃ θ : Fin 3 → UnitAddCircle,
      (∀ i : Fin h, θ ∉ dispersionLowMissed P h i) ∧
      (∀ r : Fin 64, θ ∉ dispersionTerminalMissed (L r) h) := by
  let event : Fin h ⊕ Fin 64 → Set (Fin 3 → UnitAddCircle) :=
    Sum.elim (dispersionLowMissed P h) (fun r => dispersionTerminalMissed (L r) h)
  have hl : (∑ i : Fin h, volume.real (dispersionLowMissed P h i)) ≤ (1 / (2 : ℝ) ^ 19) * 12 := by
    calc
      _ ≤ ∑ i : Fin h, (1 / (2 : ℝ) ^ 19) * (1 / (2 : ℝ) ^ ((h - 1 - i.val) / 6)) :=
        Finset.sum_le_sum fun i _ => dispersionLowMissed_budget H P hP hpos i hn
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_cyclic_geometric_le h) (by positivity)
  have ht : (∑ r : Fin 64, volume.real (dispersionTerminalMissed (L r) h)) ≤ 64 / 512 := by
    calc
      _ ≤ ∑ _r : Fin 64, (1 : ℝ) / 512 := Finset.sum_le_sum fun r _ =>
        dispersionTerminalMissed_budget H (L r) (fun a ha => hpos a (hL r ha)) hh (hs r)
      _ = _ := by norm_num
  have hsum : (∑ i, volume.real (event i)) < 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ i : Fin h, volume.real (dispersionLowMissed P h i)) +
      (∑ r : Fin 64, volume.real (dispersionTerminalMissed (L r) h)) < 1
    exact (add_le_add hl ht).trans_lt (by norm_num)
  obtain ⟨θ, hθ⟩ := exists_avoid_circle_events event hsum
  exact ⟨θ, fun i => hθ (Sum.inl i), fun r => hθ (Sum.inr r)⟩

end Erdos963
