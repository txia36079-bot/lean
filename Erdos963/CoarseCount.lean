import Erdos963.PrimeBalance

open scoped BigOperators

namespace Erdos963

/-- Two different prime residue conditions fit at most
`m / (h * p) + 1` integers in an interval of length `m`. -/
theorem card_coarse_joint_residue_le {m h p : ℕ}
    (hh : h.Prime) (hp : p.Prime) (hne : h ≠ p)
    (D : Finset ℤ)
    (hDS : D ⊆ (Finset.range m).image fun z : ℕ => (z : ℤ))
    (hDh : ∀ x ∈ D, ∀ y ∈ D, (y : ZMod h) = (x : ZMod h))
    (hDp : ∀ x ∈ D, ∀ y ∈ D, (y : ZMod p) = (x : ZMod p)) :
    D.card ≤ m / (h * p) + 1 := by
  classical
  by_cases hD : D.Nonempty
  · obtain ⟨d, hd⟩ := hD
    let A := D.image Int.toNat
    have nonneg_mem {x : ℤ} (hx : x ∈ D) : 0 ≤ x := by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (hDS hx)
      positivity
    have hcard : A.card = D.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have he := congrArg (fun z : ℕ => (z : ℤ)) hab
      simpa only [Int.toNat_of_nonneg (nonneg_mem ha),
        Int.toNat_of_nonneg (nonneg_mem hb)] using he
    have hA : A ⊆ Finset.range m := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hDS hx)
      simpa using hz
    let P : Finset ℕ := {h, p}
    have hP : ∀ q ∈ P, q.Prime := by
      intro q hq
      rcases (show q = h ∨ q = p by simpa [P] using hq) with rfl | rfl
      · exact hh
      · exact hp
    have hAfull :
        A.filter (fun a => ∀ q ∈ P, a ≡ d.toNat [MOD q]) = A := by
      apply Finset.filter_true_of_mem
      intro a ha q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have hq' : (x : ZMod q) = (d : ZMod q) := by
        rcases (show q = h ∨ q = p by simpa [P] using hq) with rfl | rfl
        · exact hDh d hd x hx
        · exact hDp d hd x hx
      have hx' := Int.toNat_of_nonneg (nonneg_mem hx)
      have hd' := Int.toNat_of_nonneg (nonneg_mem hd)
      simpa only [← Int.cast_natCast (R := ZMod q), hx', hd'] using hq'
    have h := card_common_residues_le A hA P hP (fun _ => d.toNat)
    rw [hAfull, hcard] at h
    simpa [P, hne, Finset.prod_pair] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
    simp

end Erdos963
