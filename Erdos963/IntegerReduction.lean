import Erdos963.Basic
import Erdos.Problem963.IntegerModel

open Filter
open scoped Pointwise

namespace Erdos963

/-- The integer form of Theorem 1.3. -/
def IntegerTheorem13 (positiveOnly : Bool) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ A : Finset ℤ, N ≤ A.card →
    (positiveOnly = true → ∀ a ∈ A, 0 < a) →
    ∃ B ⊆ A, AddDissociated (B : Set ℤ) ∧ lowerBound A.card - C ≤ (B.card : ℝ)

theorem theorem13_of_integerTheorem13 (hint : IntegerTheorem13 false) : Theorem13 := by
  classical
  obtain ⟨C, N, h⟩ := hint
  refine ⟨C, N, ?_⟩
  intro A hA
  obtain ⟨g, hg, hrel⟩ := Erdos.Problem963.exists_integer_subset_sum_model A
  let S : Finset ℤ := (Finset.univ : Finset A).image g
  have hcard : S.card = A.card := by simp [S, Finset.card_image_of_injective _ hg]
  obtain ⟨T, hTS, hDT, hsize⟩ := h S (hcard.symm ▸ hA) (by simp)
  obtain ⟨B, _, hB⟩ := Finset.subset_image_iff.mp hTS
  let f : A → ℝ := Subtype.val
  refine ⟨B.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  · exact Erdos.Problem963.addDissociated_image_of_subset_sum_reflection
      g f hg Subtype.val_injective (fun X Y => (hrel X Y).symm) B (by simpa [hB] using hDT)
  · rw [Finset.card_image_of_injective B (Subtype.val_injective : Function.Injective f)]
    simpa only [hcard, ← hB, Finset.card_image_of_injective B hg] using hsize

private theorem lowerBound_le_of_factor_three {n m : ℕ} (hm : 0 < m)
    (hn : 16 ≤ (Real.logb 2 n)) (hnm : n ≤ 3 * m) (hmn : m ≤ n) :
    lowerBound n - 3 ≤ lowerBound m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast (hm.trans_le hmn)
  let L := Real.logb 2 n
  let M := Real.logb 2 m
  have hb : (1 : ℝ) < 2 := by norm_num
  have hML : M ≤ L :=
    Real.logb_le_logb_of_le hb hmR (by exact_mod_cast hmn)
  have hL_M : L - 2 ≤ M := by
    have h₁ := Real.logb_le_logb_of_le (b := 2) hb hnR (show (n : ℝ) ≤ 4 * m by
      have h₂ : (n : ℝ) ≤ 3 * m := by exact_mod_cast hnm
      linarith)
    rw [Real.logb_mul (by norm_num) hmR.ne'] at h₁
    have hl : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one]
      · norm_num
      · norm_num
    linarith
  have hL : 16 ≤ L := hn
  have hM : 2 ≤ M := by linarith
  have hlogML : Real.logb 2 M ≤ Real.logb 2 L :=
    Real.logb_le_logb_of_le hb (by linarith) hML
  have hlogLM : Real.logb 2 L - 1 ≤ Real.logb 2 M := by
    have h₁ := Real.logb_le_logb_of_le (b := 2) hb (show 0 < L by linarith)
      (show L ≤ 2 * M by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith : M ≠ 0), Real.logb_self_eq_one] at h₁
    · linarith
    · norm_num
  have hloglogML : Real.logb 2 (Real.logb 2 M) ≤ Real.logb 2 (Real.logb 2 L) :=
    Real.logb_le_logb_of_le hb (Real.logb_pos hb (by linarith)) hlogML
  change L + (1 / 3 : ℝ) * Real.logb 2 L - 6 * Real.logb 2 (Real.logb 2 L) - 3 ≤
    M + (1 / 3 : ℝ) * Real.logb 2 M - 6 * Real.logb 2 (Real.logb 2 M)
  linarith

private theorem exists_positive_or_negative_large (A : Finset ℤ) (hA : 3 ≤ A.card) :
    A.card ≤ 3 * (A.filter (0 < ·)).card ∨ A.card ≤ 3 * (A.filter (· < 0)).card := by
  classical
  have hzero :
      (A.filter (fun a => ¬ 0 < a)).card =
        (A.filter (· < 0)).card + (A.filter (· = 0)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor <;> intro hh
      · obtain ⟨ha, hle⟩ := hh
        rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt | heq
        · exact Or.inl ⟨ha, hlt⟩
        · exact Or.inr ⟨ha, heq⟩
      · rcases hh with ⟨ha, hlt⟩ | ⟨ha, heq⟩ <;> exact ⟨ha, by omega⟩
    · exact Finset.disjoint_filter.mpr fun a ha hlt heq => by omega
  have h1 : (A.filter (· = 0)).card ≤ 1 := by
    have hs : A.filter (· = 0) ⊆ {0} := fun a ha =>
      Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
    have h := Finset.card_le_card hs
    simpa using h
  have hcard := Finset.card_filter_add_card_filter_not (s := A) (p := (0 < ·))
  rw [hzero] at hcard
  omega

theorem integerTheorem13_of_positive (hpos : IntegerTheorem13 true) : IntegerTheorem13 false := by
  classical
  obtain ⟨C, N, h⟩ := hpos
  refine ⟨C + 3, max (3 * max 1 N) (2 ^ 16), ?_⟩
  intro A hA _
  have hApos : 3 ≤ A.card := by omega
  have hL : 16 ≤ Real.logb 2 A.card := by
    have h₁ := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show 0 < (2 : ℝ) ^ (16 : ℕ) by positivity)
      (show (2 : ℝ) ^ (16 : ℕ) ≤ A.card by
        exact_mod_cast (show 2 ^ 16 ≤ A.card by omega))
    rw [Real.logb_pow, Real.logb_self_eq_one] at h₁
    · norm_num at h₁ ⊢
      exact h₁
    · norm_num
  obtain hpos | hneg := exists_positive_or_negative_large A hApos
  · let P := A.filter (0 < ·)
    have hP : N ≤ P.card := by
      change A.card ≤ 3 * P.card at hpos
      omega
    have hPpos : 0 < P.card := by
      change A.card ≤ 3 * P.card at hpos
      omega
    obtain ⟨B, hB, hd, hsize⟩ := h P hP fun _ a ha => (Finset.mem_filter.mp ha).2
    refine ⟨B, hB.trans (Finset.filter_subset _ _), hd, ?_⟩
    have hb := lowerBound_le_of_factor_three hPpos hL hpos
      (Finset.card_le_card (Finset.filter_subset _ _))
    linarith
  · let U := A.filter (· < 0)
    let P := U.image Neg.neg
    have hcard : P.card = U.card := Finset.card_image_of_injective _ neg_injective
    have hP : N ≤ P.card := by
      change A.card ≤ 3 * U.card at hneg
      omega
    have hPpos : 0 < P.card := by
      change A.card ≤ 3 * U.card at hneg
      omega
    obtain ⟨B, hB, hd, hsize⟩ := h P hP (fun _ a ha => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact neg_pos.mpr (Finset.mem_filter.mp hx).2)
    let D := B.image Neg.neg
    have hDB : (D : Set ℤ) = -(B : Set ℤ) := by
      simp [D, Set.image_neg_eq_neg]
    refine ⟨D, ?_, hDB.symm ▸ (addDissociated_neg.mpr hd), ?_⟩
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hB hb)
      simpa using (Finset.mem_filter.mp hx).1
    · have hb := lowerBound_le_of_factor_three hPpos hL (by rwa [hcard])
        (by rw [hcard]; exact Finset.card_le_card (Finset.filter_subset _ _))
      rw [show D.card = B.card from Finset.card_image_of_injective _ neg_injective]
      linarith

end Erdos963
