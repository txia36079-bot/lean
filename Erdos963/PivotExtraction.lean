import Erdos963.LocalTheorem
import Erdos963.CoarseCount

open scoped BigOperators

namespace Erdos963

/-- Extract the marked affine family from the candidate pivots and their fine-box
representatives. The two cardinality bounds on the coarse class supply the
numerical hypotheses for both the assembly and the final size estimate. -/
theorem exists_marked_local_of_candidate_pivots {m : ℕ} {C : ℝ}
    (Q : LocalBudget m C) (S : Finset ℕ) (hS : S ⊆ Finset.range m)
    (ρ w : ℕ → ℝ) (hmarks : ∀ z ∈ S, ρ z ∈ Set.Icc 0 1 ∧ w z ∈ Set.Icc 0 1)
    (h p : ℕ) (hh : h ∈ primesInWindow Q.H) (hp : p ∈ primesInWindow Q.P)
    (X : Finset ℤ) (hX : X.Nonempty) (hXS : X ⊆ S.image (fun z : ℕ => (z : ℤ)))
    (hsize : m ≤ 64 * X.card)
    (hfine : ∀ x₀ ∈ X, ∃ (z : Fin Q.g → ℤ) (b : ZMod h) (c : ZMod p),
      (∀ i, z i ∈ S.image (fun n : ℕ => (n : ℤ))) ∧
      (∀ i, (z i : ZMod h) = b) ∧ (x₀ : ZMod h) ≠ b ∧
      (∀ i, (z i : ZMod p) = c + (Q.v i : ZMod p)) ∧
      (∀ i j, dist (markedPoint m ρ w (z i).toNat)
        (markedPoint m ρ w (z j).toNat) ≤ (Q.B : ℝ) / m) ∧
      (∀ i, dist (markedPoint m ρ w x₀.toNat)
        (markedPoint m ρ w (z i).toNat) ≤ (Q.B : ℝ) / m)) :
    ∃ (g : ℕ) (v : Fin g → ℕ) (pivot : Fin g),
      (∀ i, v i ∈ S) ∧ AffineDissociated (fun i => (v i : ℤ)) ∧
      (∑ i, dist (markedPoint m ρ w (v i)) (markedPoint m ρ w (v pivot))) < 1 ∧
      blockLowerBound m - C ≤ (g : ℝ) := by
  classical
  have hprime : h.Prime := (mem_primesInWindow.mp hh).2.2
  have pprime : p.Prime := (mem_primesInWindow.mp hp).2.2
  let : Fact h.Prime := ⟨hprime⟩
  let : NeZero h := ⟨hprime.ne_zero⟩
  let : NeZero p := ⟨pprime.ne_zero⟩
  let Φ : ℤ → Fin 3 → ℝ := fun x => markedPoint m ρ w x.toNat
  have hΦ : ∀ x ∈ X, ∀ i, Φ x i ∈ Set.Icc 0 1 := by
    intro x hx i
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (hXS hx)
    have hnm := Finset.mem_range.mp (hS hn)
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hnm)
    have hnle : (n : ℝ) ≤ m := by exact_mod_cast hnm.le
    fin_cases i
    · simpa [Φ, markedPoint] using
        (show (n : ℝ) / m ∈ Set.Icc 0 1 from
          ⟨div_nonneg (Nat.cast_nonneg n) hm.le, (div_le_one hm).mpr hnle⟩)
    · simpa [Φ, markedPoint] using (hmarks n hn).1
    · simpa [Φ, markedPoint] using (hmarks n hn).2
  obtain ⟨D, hDX, hD, hcard, hDh, hDp, hbox⟩ :=
    exists_coarse_joint_residue (h := h) (p := p) Q.coarse_pos Φ X hX hΦ
  have hDcard : X.card ≤ (Q.K ^ 3 * h * p) * D.card := by exact_mod_cast hcard
  have hDsize : m ≤ 64 * (Q.K ^ 3 * h * p) * D.card := by
    simpa only [mul_assoc] using hsize.trans (Nat.mul_le_mul_left 64 hDcard)
  have hDS := hDX.trans hXS
  have hDupper := card_coarse_joint_residue_le hprime pprime
    (Q.distinct_primes h hh p hp) D
    (hDS.trans (Finset.image_subset_image hS)) hDh hDp
  obtain ⟨hcount, hclose, hresult⟩ := Q.coarse_budget h hh p hp D.card hD.card_pos hDsize hDupper
  obtain ⟨z, pivot, hz, hdis, hsum⟩ :=
    exists_marked_family_of_coarse_class Q.v (Q.balanced_modular p hp) Q.label_pos
      D hD Φ hcount hclose hDh hDp hbox (S.image fun n : ℕ => (n : ℤ))
      hDS (fun x hx => hfine x (hDX hx))
  let v := fun i => (z i).toNat
  have hv (i : Fin (Q.g + Nat.log 2 D.card)) : v i ∈ S ∧ (v i : ℤ) = z i := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (hz i)
    simp [v, ← he, hn]
  refine ⟨Q.g + Nat.log 2 D.card, v, pivot, (fun i => (hv i).1), ?_, hsum, hresult⟩
  have hcoe : (fun i => (v i : ℤ)) = z := funext fun i => (hv i).2
  rw [hcoe]
  exact hdis

end Erdos963
