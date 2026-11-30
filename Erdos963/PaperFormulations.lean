import Erdos963.OrderedModel

open scoped BigOperators

namespace Erdos963

private theorem exists_equiv_finset_image {ι : Type*} [Fintype ι]
    (v : ι → ℕ) (hinj : Function.Injective v) :
    ∃ E : ι ≃ (Finset.univ.image v : Finset ℕ), ∀ z, (E.symm z |> v) = z.val := by
  classical
  let w : ι → (Finset.univ.image v : Finset ℕ) :=
    fun i => ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hw : Function.Bijective w := by
    constructor
    · intro i j h
      exact hinj (congrArg Subtype.val h)
    · intro z
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.property
      exact ⟨i, Subtype.ext hi⟩
  let E := Equiv.ofBijective w hw
  refine ⟨E, fun z => ?_⟩
  exact congrArg Subtype.val (E.apply_symm_apply z)

private theorem injective_of_affineDissociated {ι : Type*} [Fintype ι]
    {v : ι → ℕ} (hv : AffineDissociated (fun i => (v i : ℤ))) :
    Function.Injective v := by
  have hz : Erdos1.BalancedModular 0 v := by
    intro e he hb hsum
    apply hv e he hb
    simpa using hsum
  exact hz.injective

/-- The finite-set statement of Theorem 4.2, with the manuscript's density. -/
theorem doubly_marked_local_bound_finset :
    ∃ (C : ℝ) (N : ℕ), ∀ (m : ℕ), N ≤ m →
      ∀ (S : Finset ℕ), S ⊆ Finset.range m → m ≤ 3 * S.card →
      ∀ ρ w : ℕ → ℝ, (∀ z ∈ S, ρ z ∈ Set.Icc 0 1 ∧ w z ∈ Set.Icc 0 1) →
      ∃ U ⊆ S, ∃ x ∈ U, AffineDissociated (fun z : U => (z.val : ℤ)) ∧
          (∑ z ∈ U, dist (markedPoint m ρ w z) (markedPoint m ρ w x)) < 1 ∧
          blockLowerBound m - C ≤ (U.card : ℝ) := by
  classical
  obtain ⟨C, N, h⟩ := doubly_marked_local_bound_third
  refine ⟨C, N, ?_⟩
  intro m hm S hS hCard ρ w hMarks
  obtain ⟨g, v, pivot, hv, hd, hdist, hsize⟩ := h m hm S hS hCard ρ w hMarks
  let U := Finset.univ.image v
  have hInj := injective_of_affineDissociated hd
  obtain ⟨E, hE⟩ := exists_equiv_finset_image v hInj
  have hCardU : U.card = g := by
    simpa only [U, Fintype.card_fin, Finset.card_univ] using
       Finset.card_image_of_injective Finset.univ hInj
  refine ⟨U, ?_, v pivot, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hv i
  · have heq : ((fun i => (v i : ℤ)) ∘ E.symm) = (fun z : U => (z.val : ℤ)) :=
      funext fun z => congrArg Int.ofNat (hE z)
    rw [← heq]
    exact hd.comp_equiv E.symm
  · unfold U
    rw [Finset.sum_image (fun i _ j _ he => hInj he)]
    exact hdist
  · rwa [hCardU]

/-- The finite-set statement of Lemma 5.1, including the exact sum defining
the scale. The modular statement holds for every modulus at least that scale. -/
theorem exists_scalable_label_set :
    ∃ (C : ℝ) (N : ℕ), ∀ m : ℕ, N ≤ m → ∃ V : Finset ℕ,
      let P := 1 + V.sum id
      (m : ℝ) / (2 * (Real.logb 2 m) ^ 6) < (P : ℝ) ∧
      (P : ℝ) ≤ (m : ℝ) / (Real.logb 2 m) ^ 6 ∧
      (V.card : ℝ) ≤ 2 * Real.logb 2 m ∧
      (1 / 3 : ℝ) * Real.logb 2 (Real.logb 2 m) -
        Real.logb 2 (Real.logb 2 (Real.logb 2 m)) - C ≤
        (V.card : ℝ) - Real.logb 2 P ∧
      (∀ p : ℕ, P ≤ p → Erdos1.BalancedModular p (fun z : V => z.val)) := by
  classical
  obtain ⟨C, N, h⟩ := exists_scalable_labels
  refine ⟨C, N, ?_⟩
  intro m hm
  obtain ⟨g, P, v, _, hscale, hlo, hhi, hcard, hrank, hbal⟩ := h m hm
  have hInj := (hbal P le_rfl).injective
  let V := Finset.univ.image v
  obtain ⟨E, hE⟩ := exists_equiv_finset_image v hInj
  have hCardV : V.card = g := by
    simpa only [V, Fintype.card_fin, Finset.card_univ] using
      Finset.card_image_of_injective Finset.univ hInj
  have hP : 1 + V.sum id = P := by
    unfold V
    rw [Finset.sum_image (fun i _ j _ he => hInj he), hscale]
    rfl
  refine ⟨V, ?_⟩
  dsimp only
  rw [hP]
  refine ⟨hlo, hhi, by rwa [hCardV], by rwa [hCardV], ?_⟩
  intro p hp
  have heq : v ∘ E.symm = (fun z : V => z.val) := funext hE
  rw [← heq]
  exact balancedModular_comp_equiv (hbal p hp) E.symm

end Erdos963
