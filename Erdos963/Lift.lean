import Erdos963.Basic

open scoped BigOperators

namespace Erdos963

private theorem centered_sum {ι : Type*} [Fintype ι] (e : ι → ℤ) (x : ι → ℝ)
    (c : ℝ) (he : (∑ i, e i) = 0) :
    (∑ i, (e i : ℝ) * x i) = ∑ i, (e i : ℝ) * (x i - c) := by
  have he' : (∑ i, (e i : ℝ)) = 0 := by exact_mod_cast he
  simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, he']

/-- The lifting argument of Corollary 4.1. The floor identities are stated as
equalities so the lemma applies to any witnesses for the two marks. -/
theorem signedDissociated_of_marked_projection
    {ι : Type*} [Fintype ι] (pivot : ι)
    {a w ρ : ι → ℝ} {z b : ι → ℤ} {m : ℕ} {u θ : ℝ}
    (hm : 0 < m) (hu : 0 < u)
    (ha : ∀ i, a i = u * (1 + w i))
    (hw : 0 ≤ w pivot)
    (hproj : ∀ i, (z i : ℝ) + ρ i = m * θ * a i - m * (b i : ℝ))
    (hW : (∑ i, |w i - w pivot|) < 1)
    (hR : (∑ i, |ρ i - ρ pivot|) < 1)
    (hZ : (∑ i, |(z i : ℝ) / m - (z pivot : ℝ) / m|) < 1)
    (hD : AffineDissociated z) : SignedDissociated a := by
  intro e he hrel
  have hwrel : (∑ i, (e i : ℝ) * (1 + w i)) = 0 := by
    have h := hrel
    simp only [ha] at h
    simp_rw [show ∀ i, (e i : ℝ) * (u * (1 + w i)) =
      u * ((e i : ℝ) * (1 + w i)) by intro i; ring, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hu.ne'
  have hwcenter :
      (∑ i, (e i : ℝ) * (w i - w pivot)) =
        -(1 + w pivot) * (∑ i, (e i : ℝ)) := by
    calc
      _ = ∑ i, ((e i : ℝ) * (1 + w i) - (1 + w pivot) * (e i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hwrel, zero_sub, neg_mul]
  have hWsmall := (abs_weighted_sum_le he (fun i => w i - w pivot)).trans_lt hW
  rw [hwcenter, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 + w pivot)] at hWsmall
  have heR : |∑ i, (e i : ℝ)| < 1 := by
    nlinarith [abs_nonneg (∑ i, (e i : ℝ))]
  have he0 : (∑ i, e i) = 0 :=
    integer_eq_zero_of_abs_lt_one (by simpa only [Int.cast_sum] using heR)
  let Z : ℤ := ∑ i, e i * z i
  let K : ℤ := -(∑ i, e i * b i)
  have hsum : (Z : ℝ) + (∑ i, (e i : ℝ) * ρ i) = m * (K : ℝ) := by
    calc
      _ = ∑ i, (e i : ℝ) * ((z i : ℝ) + ρ i) := by
        simp [Z, mul_add, Finset.sum_add_distrib]
      _ = ∑ i, (m * θ * ((e i : ℝ) * a i) - m * ((e i : ℝ) * (b i : ℝ))) := by
        simp_rw [hproj]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp [K, Finset.sum_sub_distrib, ← Finset.mul_sum, hrel]
  have hRsmall : |∑ i, (e i : ℝ) * ρ i| < 1 := by
    rw [centered_sum e ρ (ρ pivot) he0]
    exact (abs_weighted_sum_le he (fun i => ρ i - ρ pivot)).trans_lt hR
  have hZsmall : |(Z : ℝ) / m| < 1 := by
    have hcast : (Z : ℝ) / m = ∑ i, (e i : ℝ) * ((z i : ℝ) / m) := by
      simp [Z, Finset.sum_div, mul_div_assoc]
    rw [hcast, centered_sum e (fun i => (z i : ℝ) / m) ((z pivot : ℝ) / m) he0]
    exact (abs_weighted_sum_le he (fun i => (z i : ℝ) / m - (z pivot : ℝ) / m)).trans_lt hZ
  have hρcast : (∑ i, (e i : ℝ) * ρ i) = (((m : ℤ) * K - Z : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hρcast] at hRsmall
  have hmod := integer_eq_zero_of_abs_lt_one hRsmall
  have hZeq : Z = (m : ℤ) * K := by omega
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [hZeq] at hZsmall
  push_cast at hZsmall
  have hcancel : (m : ℝ) * (K : ℝ) / (m : ℝ) = (K : ℝ) := by field_simp
  rw [hcancel] at hZsmall
  have hK := integer_eq_zero_of_abs_lt_one hZsmall
  exact hD e he he0 (by simpa [hK] using hZeq)

end Erdos963
