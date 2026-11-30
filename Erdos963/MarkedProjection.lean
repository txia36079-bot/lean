import Erdos963.Lift

open scoped BigOperators

namespace Erdos963

/-- The bound in the single-block statement, before subtracting a constant. -/
noncomputable def blockLowerBound (m : ℕ) : ℝ :=
  Real.logb 2 m + (1 / 3 : ℝ) * Real.logb 2 (Real.logb 2 m) -
    5 * Real.logb 2 (Real.logb 2 (Real.logb 2 m))

noncomputable def markedPoint (m : ℕ) (ρ w : ℕ → ℝ) (z : ℕ) : Fin 3 → ℝ :=
  ![(z : ℝ) / (m : ℝ), ρ z, w z]

/-- The doubly marked local theorem. The proof needs only fixed positive
density, so it is useful to state the density denominator as a parameter. -/
def LocalBound42 (density : ℕ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ (m : ℕ), N ≤ m →
    ∀ (S : Finset ℕ), S ⊆ Finset.range m → m ≤ density * S.card →
    ∀ ρ w : ℕ → ℝ, (∀ z ∈ S, ρ z ∈ Set.Icc 0 1 ∧ w z ∈ Set.Icc 0 1) →
    ∃ (g : ℕ) (v : Fin g → ℕ) (pivot : Fin g),
      (∀ i, v i ∈ S) ∧ AffineDissociated (fun i => (v i : ℤ)) ∧
      (∑ i, dist (markedPoint m ρ w (v i)) (markedPoint m ρ w (v pivot))) < 1 ∧
      blockLowerBound m - C ≤ (g : ℝ)

/-- An explicit witness for the bin projection of one multiplicative block. -/
structure MarkedProjection (A : Finset ℝ) (u : ℝ) (density : ℕ) where
  bins : Finset ℕ
  representative : ℕ → ℝ
  phase : ℝ
  fracMark : ℕ → ℝ
  scaleMark : ℕ → ℝ
  floorPart : ℕ → ℤ
  bins_range : bins ⊆ Finset.range A.card
  bins_dense : A.card ≤ density * bins.card
  mem_original : ∀ z ∈ bins, representative z ∈ A
  marks_range : ∀ z ∈ bins, fracMark z ∈ Set.Icc 0 1 ∧ scaleMark z ∈ Set.Icc 0 1
  scale_eq : ∀ z ∈ bins, representative z = u * (1 + scaleMark z)
  phase_eq : ∀ z ∈ bins, (z : ℝ) + fracMark z =
    (A.card : ℝ) * phase * representative z - (A.card : ℝ) * (floorPart z : ℝ)

/-- Corollary 4.1 follows from the local theorem and the existence of the marked
projection. This proof uses the exact coefficients of the single-block bound. -/
theorem exists_dissociated_of_localBound_and_projection {density : ℕ}
    (hlocal : LocalBound42 density) :
    ∃ (C : ℝ) (N : ℕ), ∀ (A : Finset ℝ) (u : ℝ),
      N ≤ A.card → 0 < u → MarkedProjection A u density →
      ∃ B ⊆ A, AddDissociated (B : Set ℝ) ∧ blockLowerBound A.card - C ≤ (B.card : ℝ) := by
  classical
  obtain ⟨C, N, h⟩ := hlocal
  refine ⟨C, max 1 N, ?_⟩
  intro A u hA hu Q
  have hN : N ≤ A.card := (le_max_right _ _).trans hA
  have hm : 0 < A.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hA)
  obtain ⟨g, v, x, hv, hd, hdist, hsize⟩ :=
    h A.card hN Q.bins Q.bins_range Q.bins_dense Q.fracMark Q.scaleMark Q.marks_range
  let a : Fin g → ℝ := fun i => Q.representative (v i)
  have hdist' (j : Fin 3) :
      (∑ i, |markedPoint A.card Q.fracMark Q.scaleMark (v i) j -
                 markedPoint A.card Q.fracMark Q.scaleMark (v x) j|) < 1 := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans_lt hdist
    simpa [Real.dist_eq] using dist_le_pi_dist
      (markedPoint A.card Q.fracMark Q.scaleMark (v i))
      (markedPoint A.card Q.fracMark Q.scaleMark (v x)) j
  have ha : SignedDissociated a :=
    signedDissociated_of_marked_projection x
      (θ := Q.phase) (z := fun i => (v i : ℤ)) (b := Q.floorPart ∘ v)
      (w := Q.scaleMark ∘ v) (ρ := Q.fracMark ∘ v)
      hm hu (fun i => Q.scale_eq _ (hv i)) (Q.marks_range _ (hv x)).2.1
      (fun i => by simpa using Q.phase_eq _ (hv i))
      (by simpa [markedPoint] using hdist' 2)
      (by simpa [markedPoint] using hdist' 1)
      (by simpa [markedPoint] using hdist' 0) hd
  refine ⟨Finset.univ.image a, ?_, ha.image, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Q.mem_original _ (hv i)
  · simpa [Finset.card_image_of_injective _ ha.injective] using hsize

end Erdos963
