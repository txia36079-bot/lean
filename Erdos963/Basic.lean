import Mathlib

open scoped BigOperators

namespace Erdos963

/-- The lower bound in Theorem 1.3 before subtracting a constant. -/
noncomputable def lowerBound (n : ℕ) : ℝ :=
  Real.logb 2 n + (1 / 3 : ℝ) * Real.logb 2 (Real.logb 2 n) -
    6 * Real.logb 2 (Real.logb 2 (Real.logb 2 n))

/-- Theorem 1.3, expressed as the existence of a large subset of each input set. -/
def Theorem13 : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ A : Finset ℝ, N ≤ A.card →
    ∃ B ⊆ A, AddDissociated (B : Set ℝ) ∧ lowerBound A.card - C ≤ (B.card : ℝ)

/-- Signed coefficients with values in `{-1, 0, 1}`. -/
def Ternary {ι : Type*} (e : ι → ℤ) : Prop := ∀ i, |e i| ≤ 1

/-- The balanced signed relation formulation of affine dissociation for an indexed family. -/
def AffineDissociated {ι : Type*} [Fintype ι] (z : ι → ℤ) : Prop :=
  ∀ e : ι → ℤ, Ternary e → (∑ i, e i) = 0 → (∑ i, e i * z i) = 0 → e = 0

/-- No nonzero ternary relation among the real weights. -/
def SignedDissociated {ι : Type*} [Fintype ι] (a : ι → ℝ) : Prop :=
  ∀ e : ι → ℤ, Ternary e → (∑ i, (e i : ℝ) * a i) = 0 → e = 0

theorem SignedDissociated.sum_injective {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : SignedDissociated a) : Function.Injective (fun s : Finset ι => s.sum a) := by
  classical
  intro s t hst
  let e : ι → ℤ := fun i => (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
  have he : Ternary e := by
    intro i
    dsimp [e]
    split_ifs <;> norm_num
  have h : (∑ i, (e i : ℝ) * a i) = 0 := by
    simpa [e, Int.cast_sub, apply_ite Int.cast, sub_mul, ite_mul, Finset.sum_sub_distrib]
      using (sub_eq_zero.mpr hst)
  have hz := ha e he h
  ext i
  have hi : e i = 0 := congrFun hz i
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [e, his, hit] at hi ⊢

theorem SignedDissociated.injective {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : SignedDissociated a) : Function.Injective a := by
  classical
  intro i j h
  have h' : ({i} : Finset ι) = {j} := ha.sum_injective (by simpa using h)
  simpa using h'

theorem SignedDissociated.image {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : SignedDissociated a) :
    AddDissociated ((Finset.univ.image a : Finset ℝ) : Set ℝ) := by
  classical
  intro s hs t ht heq
  have hs' : s ⊆ Finset.univ.image a := Finset.coe_subset.mp hs
  have ht' : t ⊆ Finset.univ.image a := Finset.coe_subset.mp ht
  obtain ⟨S, hS⟩ := Finset.subset_univ_image_iff.mp hs'
  obtain ⟨T, hT⟩ := Finset.subset_univ_image_iff.mp ht'
  have himage (U : Finset ι) : (U.image a).sum id = U.sum a :=
    Finset.sum_image (fun i _ j _ h => ha.injective h)
  have heq' : S = T := ha.sum_injective (by simpa only [← himage, hS, hT, id_eq] using heq)
  exact hS.symm.trans ((congrArg (Finset.image a) heq').trans hT)

theorem abs_weighted_sum_le {ι : Type*} [Fintype ι] {e : ι → ℤ}
    (he : Ternary e) (x : ι → ℝ) :
    |∑ i, (e i : ℝ) * x i| ≤ ∑ i, |x i| := by
  calc
    _ ≤ ∑ i, |(e i : ℝ) * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have hei : |(e i : ℝ)| ≤ 1 := by exact_mod_cast he i
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hei (abs_nonneg (x i))

theorem abs_sum_coeff_le {ι : Type*} [Fintype ι] {e : ι → ℤ} (he : Ternary e) :
    |∑ i, e i| ≤ (Fintype.card ι : ℤ) := calc
  _ ≤ ∑ i, |e i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i : ι, (1 : ℤ) := Finset.sum_le_sum fun i _ => he i
  _ = _ := by simp

theorem integer_eq_zero_of_abs_lt_one {x : ℤ} (h : |(x : ℝ)| < 1) : x = 0 := by
  have hx : |x| < (1 : ℤ) := by exact_mod_cast h
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  omega

end Erdos963
