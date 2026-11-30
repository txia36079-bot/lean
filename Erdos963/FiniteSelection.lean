import Erdos963.Boxes
import Erdos963.PrimeBalance
import Erdos963.SieveEmbedding
import Erdos963.CoarseBox

open scoped BigOperators

namespace Erdos963

open Classical in
/-- Select a modal residue class from an interval whose residue classes all have
size at most half the original set. -/
theorem exists_balanced_residue_subset {M h : ℕ} [NeZero h] (A : Finset (Fin M))
    (J : ℤ)
    (hb : ∀ b : ZMod h, 2 * (A.filter (fun i => ((J + (i.val : ℤ) : ℤ) : ZMod h) = b)).card
      ≤ A.card) :
    ∃ b : ZMod h, ∃ R ⊆ A, (∀ i ∈ R, ((J + (i.val : ℤ) : ℤ) : ZMod h) = b) ∧
      (∀ i ∈ A \ R, ((J + (i.val : ℤ) : ℤ) : ZMod h) ≠ b) ∧
      A.card ≤ h * R.card ∧ A.card ≤ 2 * (A \ R).card := by
  classical
  let f : Fin M → ZMod h := fun i => ((J + (i.val : ℤ) : ℤ) : ZMod h)
  let F (b : ZMod h) := A.filter (fun i => f i = b)
  have hm : ((Finset.univ : Finset (ZMod h))).Nonempty := Finset.univ_nonempty
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun b => (F b).card) hm
  have hsum : A.card = ∑ c : ZMod h, (F c).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hcard : A.card ≤ h * (F b).card := calc
    _ = ∑ c : ZMod h, (F c).card := hsum
    _ ≤ ∑ _c : ZMod h, (F b).card := Finset.sum_le_sum hmax
    _ = _ := by simp [ZMod.card]
  refine ⟨b, F b, Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.mp hi).2, ?_, hcard, ?_⟩
  · intro i hi heq
    obtain ⟨hiA, hnot⟩ := Finset.mem_sdiff.mp hi
    exact hnot (Finset.mem_filter.mpr ⟨hiA, heq⟩)
  · have h := hb b
    change 2 * (F b).card ≤ A.card at h
    have hsub : F b ⊆ A := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    omega

/-- Choose a coarse box and a joint residue class via a single finite pigeonhole
argument. The residues are retained separately to avoid natural subtraction. -/
theorem exists_coarse_joint_residue {K h p : ℕ} [NeZero h] [NeZero p]
    (hK : 0 < K) (Φ : ℤ → Fin 3 → ℝ)
    (X : Finset ℤ) (hX : X.Nonempty)
    (hΦ : ∀ x ∈ X, ∀ i, Φ x i ∈ Set.Icc 0 1) :
    ∃ D ⊆ X, D.Nonempty ∧
      (X.card : ℝ) ≤ ((K : ℝ) ^ 3 * h * p) * D.card ∧
      (∀ x ∈ D, ∀ y ∈ D, (y : ZMod h) = (x : ZMod h)) ∧
      (∀ x ∈ D, ∀ y ∈ D, (y : ZMod p) = (x : ZMod p)) ∧
      (∀ x ∈ D, ∀ y ∈ D, dist (Φ y) (Φ x) ≤ 1 / (K : ℝ)) := by
  classical
  let Y := (Fin 3 → Fin K) × (ZMod h × ZMod p)
  let key : ℤ → Y := fun x => (fun i => gridIndex K hK (Φ x i), (x, x))
  let F (b : Y) := X.filter (fun x => key x = b)
  have hY : Nonempty Y := ⟨key 0⟩
  obtain ⟨b, _, hb⟩ :=
    Finset.exists_max_image (Finset.univ : Finset Y) (fun b => (F b).card) Finset.univ_nonempty
  have hsum : X.card = ∑ c : Y, (F c).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hcard : X.card ≤ Fintype.card Y * (F b).card := calc
    _ = ∑ c : Y, (F c).card := hsum
    _ ≤ ∑ _c : Y, (F b).card := Finset.sum_le_sum hb
    _ = _ := by simp
  have hD : (F b).Nonempty := Finset.card_pos.mp (by
    have := hX.card_pos
    by_contra! h
    have hz : (F b).card = 0 := by omega
    rw [hz, mul_zero] at hcard
    omega)
  have hDcard : X.card ≤ K ^ 3 * h * p * (F b).card := by
    simpa [Y, ZMod.card, Fintype.card_fun, mul_assoc] using hcard
  refine ⟨F b, Finset.filter_subset _ _, hD, by exact_mod_cast hDcard, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact congrArg (fun c : Y => c.2.1) ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm)
  · intro x hx y hy
    exact congrArg (fun c : Y => c.2.2) ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm)
  · intro x hx y hy
    have heq : key y = key x := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm
    apply (dist_pi_le_iff (by positivity : 0 ≤ 1 / (K : ℝ))).mpr
    intro i
    rw [Real.dist_eq]
    exact abs_sub_le_inv_of_gridIndex_eq hK
      (hΦ y (Finset.mem_filter.mp hy).1 i) (hΦ x (Finset.mem_filter.mp hx).1 i)
      (congrArg (fun c : Y => c.1 i) heq)

end Erdos963
