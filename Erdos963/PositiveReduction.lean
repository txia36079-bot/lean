import Erdos963.DyadicBlocks

open scoped BigOperators

namespace Erdos963

/-- Independent choices of sign preserve dissociation of an indexed family. -/
private theorem signedDissociated_of_abs {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (h : SignedDissociated (fun i => |a i|)) : SignedDissociated a := by
  classical
  intro e he hsum
  let c : ι → ℤ := fun i => if 0 ≤ a i then e i else -e i
  have hc : Ternary c := by
    intro i
    by_cases hi : 0 ≤ a i <;> simpa [c, hi] using he i
  have hprod (i : ι) : (c i : ℝ) * |a i| = (e i : ℝ) * a i := by
    by_cases hi : 0 ≤ a i
    · simp [c, hi, abs_of_nonneg hi]
    · simp [c, hi, abs_of_neg (lt_of_not_ge hi)]
  have hz : c = 0 := h c hc (by simpa only [hprod] using hsum)
  funext i
  have hzi := congrFun hz i
  by_cases hi : 0 ≤ a i <;> simpa [c, hi] using hzi

/-- Lemma 1.4, including the lift of every dissociated subset of the positive
integer model. The integer subset-sum model can be chosen before taking
absolute values, since the individual sign choices preserve dissociation. -/
theorem exists_positive_integer_reduction (A : Finset ℝ) :
    ∃ P : Finset ℤ, (∀ p ∈ P, 0 < p) ∧ A.card ≤ 2 * P.card + 1 ∧
      A.card / 2 ≤ P.card ∧
      (∀ B ⊆ P, AddDissociated (B : Set ℤ) →
        ∃ D ⊆ A, AddDissociated (D : Set ℝ) ∧ D.card = B.card) := by
  classical
  obtain ⟨g, hg, hrel⟩ := Erdos.Problem963.exists_integer_subset_sum_model A
  let M : Finset ℤ := (Finset.univ : Finset A).image g
  let P : Finset ℤ := (M.erase 0).image abs
  have hMcard : M.card = A.card := by simp [M, Finset.card_image_of_injective _ hg]
  have hPpos : ∀ p ∈ P, 0 < p := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact abs_pos.mpr (Finset.mem_erase.mp hz).1
  have hcover : M ⊆ insert 0 (P ∪ P.image Neg.neg) := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · apply Finset.mem_insert_of_mem
      have hPz : |z| ∈ P := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hz0, hz⟩)
      by_cases hzsign : 0 ≤ z
      · exact Finset.mem_union_left _ (by simpa [abs_of_nonneg hzsign] using hPz)
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨|z|, hPz, by simp [abs_of_neg (lt_of_not_ge hzsign)]⟩
  have hcard : A.card ≤ 2 * P.card + 1 := calc
    _ = M.card := hMcard.symm
    _ ≤ (insert 0 (P ∪ P.image Neg.neg)).card := Finset.card_le_card hcover
    _ ≤ (P ∪ P.image Neg.neg).card + 1 := Finset.card_insert_le _ _
    _ ≤ (P.card + (P.image Neg.neg).card) + 1 :=
      Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ = _ := by rw [Finset.card_image_of_injective _ neg_injective, two_mul]
  refine ⟨P, hPpos, hcard, by omega, ?_⟩
  intro B hBP hB
  have hex (b : B) : ∃ a : A, |g a| = b.val := by
    obtain ⟨z, hz, habs⟩ := Finset.mem_image.mp (hBP b.property)
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz).2
    exact ⟨a, habs⟩
  choose a ha using hex
  let u : B → ℝ := fun b => (b.val : ℝ)
  let v : B → ℝ := fun b => (g (a b) : ℝ)
  let aR : B → ℝ := fun b => (a b).val
  have haInj : Function.Injective a := by
    intro b c h
    apply Subtype.ext
    rw [← ha b, ← ha c, h]
  have haR : Function.Injective aR := Subtype.val_injective.comp haInj
  have hu : SignedDissociated u := by
    have hi : Function.Injective u := Int.cast_injective.comp Subtype.val_injective
    apply signedDissociated_of_injective_image hi
    apply Erdos.Problem963.addDissociated_image_of_subset_sum_reflection Subtype.val u
      Subtype.val_injective hi
    · intro E F
      change (∑ b ∈ E, b.val) = (∑ b ∈ F, b.val) ↔
        (∑ b ∈ E, (b.val : ℝ)) = ∑ b ∈ F, (b.val : ℝ)
      simp only [← Int.cast_sum, Int.cast_inj]
    · simpa using hB
  have hv : SignedDissociated v := by
    apply signedDissociated_of_abs
    have huv : (fun b => |v b|) = u := by
      funext b
      change |(g (a b) : ℝ)| = (b.val : ℝ)
      exact_mod_cast ha b
    rw [huv]
    exact hu
  refine ⟨Finset.univ.image aR, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact (a b).property
  · apply Erdos.Problem963.addDissociated_image_of_subset_sum_reflection v aR
      hv.injective haR _ _ hv.image
    intro E F
    have h := (hrel (E.image a) (F.image a)).symm
    simp only [Erdos.Problem963.subsetSum,
      Finset.sum_image (fun i _ j _ h => haInj h)] at h
    change (∑ b ∈ E, (g (a b) : ℝ)) = (∑ b ∈ F, (g (a b) : ℝ)) ↔
      (∑ b ∈ E, (a b).val) = ∑ b ∈ F, (a b).val
    simpa only [← Int.cast_sum, Int.cast_inj] using h
  · simp [Finset.card_image_of_injective _ haR]

end Erdos963
