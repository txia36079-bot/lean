import Erdos963.CircleGeometry

open MeasureTheory
open scoped BigOperators

namespace Erdos963

/-- Failure of a three-coordinate arc test for every element of a finite set. -/
def missed (S : Finset ℕ) (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ) :
    Set (Fin 3 → UnitAddCircle) :=
  {θ | ∀ a ∈ S, ¬ ∀ j, a • θ j ∈ arc (c j) (p j)}

theorem measurableSet_missed (S : Finset ℕ) (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ) :
    MeasurableSet (missed S c p) := by
  classical
  change MeasurableSet {θ : Fin 3 → UnitAddCircle | ∀ a ∈ S, ¬ ∀ j, a • θ j ∈ arc (c j) (p j)}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_
  have hm := MeasurableSet.iInter fun j =>
    (measurableSet_arc_hit a (c j) (p j)).preimage (measurable_pi_apply j)
  have heq : {θ : Fin 3 → UnitAddCircle | ∀ j, a • θ j ∈ arc (c j) (p j)} =
      ⋂ j : Fin 3, (fun θ : Fin 3 → UnitAddCircle => θ j) ⁻¹'
        {x : UnitAddCircle | a • x ∈ arc (c j) (p j)} := by
    ext θ
    simp
  change MeasurableSet {θ : Fin 3 → UnitAddCircle | ∀ j, a • θ j ∈ arc (c j) (p j)}
  rw [heq]
  exact hm

theorem missed_preimage_measure (S : Finset ℕ) (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ)
    (f : Fin 3 → ℕ) (hf : ∀ j, 0 < f j) :
    volume.real ((fun (θ : Fin 3 → UnitAddCircle) j => f j • θ j) ⁻¹' missed S c p) = volume.real (missed S c p) :=
  (volume_preserving_pi (fun j => circle_measurePreserving_nsmul (f j) (hf j))).measureReal_preimage
    (measurableSet_missed S c p).nullMeasurableSet

/-- If the total measure of the forbidden events is below one, one frequency
works for all tests. -/
theorem exists_avoid_circle_events {ι : Type*} [Fintype ι]
    (event : ι → Set (Fin 3 → UnitAddCircle))
    (h : (∑ i, volume.real (event i)) < 1) :
    ∃ θ : Fin 3 → UnitAddCircle, ∀ i, θ ∉ event i := by
  have hu : volume.real (Set.univ : Set (Fin 3 → UnitAddCircle)) = 1 := by
    rw [Measure.real, volume_pi, ← Set.pi_univ, Measure.pi_pi]
    simp
  by_contra! hno
  have heq : (⋃ i, event i) = Set.univ := by
    ext θ
    simpa using hno θ
  have hsum : volume.real (⋃ i, event i) ≤ ∑ i, volume.real (event i) :=
    measureReal_iUnion_fintype_le event
  rw [heq, hu] at hsum
  exact (not_lt_of_ge hsum) h

/-- Arc membership after rescaling gives a representative in a prescribed
integer congruence class. -/
theorem exists_arc_integer {x ε : ℝ} {M r : ℕ} (hM : 0 < M)
    (h : (x : UnitAddCircle) ∈ arc (((r : ℝ) / (M : ℝ)) : UnitAddCircle)
      (2 * ε / (M : ℝ))) :
    ∃ t : ℤ, (M : ℤ) ∣ t - (r : ℤ) ∧ |(M : ℝ) * x - (t : ℝ)| < ε := by
  obtain ⟨z, hz⟩ := circle_coe_mem_arc_iff.mp h
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  let t := (r : ℤ) + (M : ℤ) * z
  refine ⟨t, ⟨z, by dsimp [t]; ring⟩, ?_⟩
  have hprod : (M : ℝ) * x - (t : ℝ) =
      (M : ℝ) * (x - (r : ℝ) / (M : ℝ) - (z : ℝ)) := by
    dsimp [t]
    push_cast
    field_simp
    ring
  rw [hprod, abs_mul, abs_of_pos hM', mul_comm]
  apply (lt_div_iff₀ hM').mp
  convert hz using 1
  ring

end Erdos963
