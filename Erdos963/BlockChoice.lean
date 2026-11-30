import Mathlib

open scoped BigOperators

namespace Erdos963

/-- With a bounded number of nonempty dyadic blocks, either a very heavy block
exists or a moderately heavy block has many nonempty blocks above it. -/
theorem exists_heavy_block_or_tail (I : Finset ℕ) (weight : ℕ → ℕ) {n s H : ℕ}
    (hn : 0 < n) (hI : I.card ≤ s) (hsum : n = ∑ j ∈ I, weight j) :
    (∃ j ∈ I, n ≤ 2 * H * weight j) ∨
      ∃ j ∈ I, n ≤ 2 * s * weight j ∧ H ≤ (I.filter (j < ·)).card := by
  classical
  let large := I.filter (fun j => n ≤ 2 * s * weight j)
  let small := I.filter (fun j => ¬ n ≤ 2 * s * weight j)
  have hsumSmall : 2 * (∑ j ∈ small, weight j) ≤ n := by
    have hs : 0 < s := by
      by_contra! h
      have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hI0] at hsum
      omega
    have hsingle (j : ℕ) (hj : j ∈ small) : 2 * s * weight j ≤ n :=
      le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have hh : 2 * s * (∑ j ∈ small, weight j) ≤ small.card * n := by
      simpa [Finset.mul_sum] using Finset.sum_le_sum hsingle
    have hcard : small.card ≤ s := (Finset.card_filter_le _ _).trans hI
    apply Nat.le_of_mul_le_mul_left _ hs
    have hsub := Nat.mul_le_mul_right n hcard
    nlinarith
  have hsumLarge : n ≤ 2 * (∑ j ∈ large, weight j) := by
    have hh := Finset.sum_filter_add_sum_filter_not I (fun j => n ≤ 2 * s * weight j) weight
    change (∑ j ∈ large, weight j) + (∑ j ∈ small, weight j) = _ at hh
    omega
  have hlarge : large.Nonempty := by
    by_contra! h
    have hz := h
    simp [hz] at hsumLarge
    omega
  by_cases hH : large.card ≤ H
  · left
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image large weight hlarge
    have hbound : (∑ i ∈ large, weight i) ≤ large.card * weight j := by
      simpa using Finset.sum_le_sum hmax
    have hb := hbound.trans (Nat.mul_le_mul_right (weight j) hH)
    exact ⟨j, (Finset.mem_filter.mp hj).1, by nlinarith⟩
  · right
    let j := large.min' hlarge
    have hj : j ∈ large := Finset.min'_mem _ _
    refine ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, ?_⟩
    have hsub : large.erase j ⊆ I.filter (j < ·) := by
      intro k hk
      have hk' := Finset.mem_erase.mp hk
      have hl : j ≤ k := large.min'_le _ hk'.2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk'.2).1, lt_of_le_of_ne hl hk'.1.symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hj] at hcard
    omega

/-- Removing initial indices up to an offset costs at most that many indices. -/
theorem card_tail_ge (I : Finset ℕ) (j d : ℕ) :
    (I.filter (j < ·)).card ≤ d + (I.filter (fun i => j + d ≤ i)).card := by
  classical
  let J := I.filter (j < ·)
  let J₁ := J.filter (fun i => j + d ≤ i)
  let J₂ := J.filter (fun i => ¬ j + d ≤ i)
  have hJ := Finset.card_filter_add_card_filter_not
    (s := J) (p := fun i => j + d ≤ i)
  have hJ₁ : J₁ ⊆ I.filter fun i => j + d ≤ i := by
    intro i hi
    obtain ⟨h, hh⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hh⟩
  have hJ₂ : J₂ ⊆ Finset.Ico (j + 1) (j + d) := by
    intro i hi
    obtain ⟨h, hh⟩ := Finset.mem_filter.mp hi
    have hlt := (Finset.mem_filter.mp h).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard := Finset.card_le_card hJ₂
  simp at hcard
  have hcard' := Finset.card_le_card hJ₁
  change J₁.card + J₂.card = J.card at hJ
  change J.card ≤ d + (I.filter (fun i => j + d ≤ i)).card
  omega

/-- A third of any finite set of block indices can be chosen with gaps at least three. -/
theorem exists_third_spaced (I : Finset ℕ) :
    ∃ J ⊆ I, I.card ≤ 3 * J.card ∧
      ∀ x ∈ J, ∀ y ∈ J, x < y → x + 3 ≤ y := by
  classical
  let f : ℕ → Fin 3 := fun i => ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  let F (b : Fin 3) := I.filter (fun i => f i = b)
  obtain ⟨b, _, hb⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun b => (F b).card) Finset.univ_nonempty
  have hsum : I.card = ∑ c : Fin 3, (F c).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hcard : I.card ≤ 3 * (F b).card := calc
    _ = ∑ c : Fin 3, (F c).card := hsum
    _ ≤ ∑ _c : Fin 3, (F b).card := Finset.sum_le_sum hb
    _ = _ := by simp
  refine ⟨F b, Finset.filter_subset _ _, hcard, ?_⟩
  intro x hx y hy hxy
  have hmod : x % 3 = y % 3 := congrArg Fin.val
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  omega

end Erdos963
