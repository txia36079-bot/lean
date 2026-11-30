import Erdos963.Main
import Erdos963.PaperDefinitions

open scoped BigOperators

namespace Erdos963

/-- A rational linear functional can preserve the signs of any finite
collection of positive real numbers. -/
theorem exists_rational_linearMap_positive (D : Finset ℝ)
    (hD : ∀ x ∈ D, 0 < x) :
    ∃ F : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ D, 0 < F x := by
  classical
  let I := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let b : Module.Basis I ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  let eval (x : ℝ) (t : I → ℝ) :=
    ∑ i ∈ (b.repr x).support, ((b.repr x i : ℚ) : ℝ) * t i
  have hcontinuous (x : ℝ) : Continuous (eval x) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  let U : Set (I → ℝ) := ⋂ x ∈ D, {t | 0 < eval x t}
  have hU : IsOpen U :=
    isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (hcontinuous x)
  have hU' : U.Nonempty := by
    refine ⟨fun i => b i, ?_⟩
    change (fun i => b i) ∈ ⋂ x ∈ D, {t | 0 < eval x t}
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro x hx
    have he : eval x (fun i => b i) = x := by
      simpa only [eval, Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] using
        b.linearCombination_repr x
    rw [he]
    exact hD x hx
  have hd : DenseRange (Pi.map (fun _ : I => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨t, ht⟩ := hd.exists_mem_open hU hU'
  refine ⟨b.constr ℚ t, ?_⟩
  intro x hx
  have h := Set.mem_iInter.mp (Set.mem_iInter.mp ht x) hx
  have he : ((b.constr ℚ t x : ℚ) : ℝ) = eval x (Pi.map (fun _ : I => ((↑) : ℚ → ℝ)) t) := by
    rw [Module.Basis.constr_apply]
    simp [eval, Finsupp.sum, Pi.map_apply]
  exact_mod_cast (show 0 < ((b.constr ℚ t x : ℚ) : ℝ) by simpa [he] using h)

/-- A finite ratio-two block of positive reals has an integer model in a
ratio-two block, preserving and reflecting every equality of subset sums. -/
theorem exists_ratio_two_integer_model (A : Finset ℝ) (hA : A.Nonempty)
    {u : ℝ} (hu : 0 < u) (hblock : ∀ x ∈ A, x ∈ Set.Icc u (2 * u)) :
    ∃ (g : A → ℤ) (v : ℤ), Function.Injective g ∧ 0 < v ∧
      (∀ a : A, v ≤ g a ∧ g a ≤ 2 * v) ∧
      (∀ B C : Finset A,
        (∑ a ∈ B, (a : ℝ)) = (∑ a ∈ C, (a : ℝ)) ↔
          (∑ a ∈ B, g a) = ∑ a ∈ C, g a) := by
  classical
  let a₀ : A := ⟨A.min' hA, A.min'_mem hA⟩
  let σ (S : Finset A) : ℝ := ∑ a ∈ S, (a : ℝ)
  let D₁ : Finset ℝ := Finset.univ.image (fun p : Finset A × Finset A => σ p.2 - σ p.1)
  let D₂ : Finset ℝ := A.image (fun a : ℝ => 2 * (a₀ : ℝ) - a)
  let D := (D₁ ∪ D₂).filter (0 < ·)
  obtain ⟨F, hF⟩ := exists_rational_linearMap_positive D (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hmap (S : Finset A) : F (σ S) = ∑ a ∈ S, F (a : ℝ) := map_sum ..
  have hlt {S T : Finset A} (h : σ S < σ T) : F (σ S) < F (σ T) := by
    have hmem : σ T - σ S ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(S, T), Finset.mem_univ _, rfl⟩),
        sub_pos.mpr h⟩
    have hh := hF _ hmem
    rwa [map_sub, sub_pos] at hh
  have hrel (B C : Finset A) :
      σ B = σ C ↔ (∑ a ∈ B, F (a : ℝ)) = ∑ a ∈ C, F (a : ℝ) := by
    rw [← hmap, ← hmap]
    constructor
    · exact congrArg F
    · intro h
      rcases lt_trichotomy (σ B) (σ C) with hl | he | hg
      · exact (ne_of_lt (hlt hl) h).elim
      · exact he
      · exact (ne_of_gt (hlt hg) h).elim
  have ha₀ : 0 < F (a₀ : ℝ) := by
    have h : σ ∅ < σ {a₀} := by
      simpa [σ] using hu.trans_le (hblock _ a₀.property).1
    simpa [σ] using hlt h
  have hbounds (a : A) : F (a₀ : ℝ) ≤ F (a : ℝ) ∧ F (a : ℝ) ≤ 2 * F (a₀ : ℝ) := by
    have h₀ : (a₀ : ℝ) ≤ (a : ℝ) := A.min'_le _ a.property
    have h₁ : (a : ℝ) ≤ 2 * (a₀ : ℝ) := by
      have hx := (hblock (a : ℝ) a.property).2
      have hy := (hblock (a₀ : ℝ) a₀.property).1
      linarith
    constructor
    · rcases lt_or_eq_of_le h₀ with hh | hh
      · have hx : σ {a₀} < σ {a} := by simpa [σ] using hh
        simpa only [σ, Finset.sum_singleton] using (hlt hx).le
      · rw [hh]
    · have hnonneg : 0 ≤ F (2 * (a₀ : ℝ) - (a : ℝ)) := by
        rcases lt_or_eq_of_le h₁ with h | h
        · apply (hF _ ?_).le
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ a.property), sub_pos.mpr h⟩
        · rw [← h, sub_self, map_zero]
      rw [two_mul, map_sub, map_add] at hnonneg
      linarith
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors ℤ) (Finset.univ : Finset A) (fun a : A => F (a : ℝ))
  let h : A → ℤ := fun a => (hb a (Finset.mem_univ a)).choose
  let g : A → ℤ := fun a => if 0 ≤ (b : ℤ) then h a else -h a
  let q : ℚ := (|(b : ℤ)| : ℤ)
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast abs_pos.mpr (nonZeroDivisors.coe_ne_zero b)
  have hg (a : A) : (g a : ℚ) = q * F (a : ℝ) := by
    have hh : (h a : ℚ) = ((b : ℤ) : ℚ) * F (a : ℝ) := by
      simpa [h, Algebra.smul_def] using (hb a (Finset.mem_univ a)).choose_spec
    by_cases hp : 0 ≤ (b : ℤ)
    · simpa [g, q, hp, abs_of_nonneg] using hh
    · rw [show g a = -h a by simp [g, hp]]
      have hq' : q = -((b : ℤ) : ℚ) := by
        dsimp [q]
        rw [abs_of_neg (lt_of_not_ge hp), Int.cast_neg]
      rw [hq', Int.cast_neg, hh, neg_mul]
  have hsum (B : Finset A) :
      ((∑ a ∈ B, g a : ℤ) : ℚ) = q * ∑ a ∈ B, F (a : ℝ) := by
    simp only [Int.cast_sum, hg, Finset.mul_sum]
  have hrel' (B C : Finset A) : σ B = σ C ↔ (∑ a ∈ B, g a) = ∑ a ∈ C, g a := by
    rw [hrel]
    constructor
    · intro he
      apply (Int.cast_inj (α := ℚ)).mp
      rw [hsum, hsum, he]
    · intro he
      apply mul_left_cancel₀ hq.ne'
      rw [← hsum, ← hsum, he]
  refine ⟨g, g a₀, ?_, ?_, ?_, hrel'⟩
  · intro a a' he
    apply Subtype.ext
    simpa only [σ, Finset.sum_singleton] using (hrel' {a} {a'}).mpr (by simpa using he)
  · have h : 0 < (g a₀ : ℚ) := by rw [hg]; exact mul_pos hq ha₀
    exact_mod_cast h
  · intro a
    have hh := hbounds a
    have h₁ := mul_le_mul_of_nonneg_left hh.1 hq.le
    have h₂ := mul_le_mul_of_nonneg_left hh.2 hq.le
    have h₁' : (g a₀ : ℚ) ≤ (g a : ℚ) := by rw [hg, hg]; exact h₁
    have h₂' : (g a : ℚ) ≤ (2 : ℚ) * (g a₀ : ℚ) := by
      rw [hg, hg]
      nlinarith only [h₂]
    exact ⟨by exact_mod_cast h₁', by exact_mod_cast h₂'⟩

/-- Corollary 4.1 in the paper's original domain of finite real sets. -/
theorem real_ratio_two_second_order_lower_bound :
    ∃ (C : ℝ) (N : ℕ), ∀ (A : Finset ℝ) (u : ℝ),
      N ≤ A.card → 0 < u → (∀ a ∈ A, a ∈ Set.Icc u (2 * u)) →
        blockLowerBound A.card - C ≤ (r A : ℝ) := by
  classical
  obtain ⟨C, N, h⟩ := exists_dissociated_intBlock_of_localBound doubly_marked_local_bound
  refine ⟨C, max N 1, ?_⟩
  intro A u hsize hu hblock
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g, v, hg, hv, hvbounds, hrel⟩ := exists_ratio_two_integer_model A hA hu hblock
  let P := Finset.univ.image g
  have hcard : P.card = A.card := by simp [P, Finset.card_image_of_injective _ hg]
  have hPsize : N ≤ P.card := by rw [hcard]; omega
  have hPblock : ∀ a ∈ P, (a : ℝ) ∈ Set.Icc (v : ℝ) (2 * (v : ℝ)) := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    have hb := hvbounds b
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  obtain ⟨B, hBP, hd, hB⟩ := h P v hPsize (by exact_mod_cast hv) hPblock
  obtain ⟨S, _, hSB⟩ := Finset.subset_image_iff.mp hBP
  let D := S.image (fun x : A => (x : ℝ))
  have hDA : D ⊆ A := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact b.property
  have hDd : AddDissociated (D : Set ℝ) :=
    Erdos.Problem963.addDissociated_image_of_subset_sum_reflection
      g (fun a : A => (a : ℝ)) hg Subtype.val_injective
      (fun U V => (hrel U V).symm) S (by rwa [hSB])
  have hDB : D.card = B.card := by
    calc
      _ = S.card := Finset.card_image_of_injective _ Subtype.val_injective
      _ = (S.image g).card := (Finset.card_image_of_injective _ hg).symm
      _ = _ := congrArg Finset.card hSB
  rw [hcard, ← hDB] at hB
  exact hB.trans (by exact_mod_cast card_le_r hDA hDd)

/-- The manuscript's density-one-third instance of the doubly marked theorem. -/
theorem doubly_marked_local_bound_third : LocalBound42 3 := by
  obtain ⟨C, N, h⟩ := doubly_marked_local_bound
  refine ⟨C, N, ?_⟩
  intro m hm S hS hd ρ w hm'
  exact h m hm S hS (by omega) ρ w hm'

end Erdos963
