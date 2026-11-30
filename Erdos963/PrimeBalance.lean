import Mathlib

open scoped BigOperators

namespace Erdos963

private theorem modEq_primeProduct {P : Finset ℕ} {a b : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, a ≡ b [MOD p]) :
    a ≡ b [MOD ∏ p ∈ P, p] := by
  rcases le_total a b with hab | hba
  · apply (Nat.modEq_iff_dvd' hab).mpr
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne)
    · intro p hp
      exact (Nat.modEq_iff_dvd' hab).mp (h p hp)
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hba).mpr
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne)
    · intro p hp
      exact (Nat.modEq_iff_dvd' hba).mp (h p hp).symm

/-- Simultaneous congruences inside one interval have the expected cardinality bound. -/
theorem card_common_residues_le {M : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.range M)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (res : ℕ → ℕ) :
    (A.filter (fun a => ∀ p ∈ P, a ≡ res p [MOD p])).card ≤ M / (∏ p ∈ P, p) + 1 := by
  classical
  let C := A.filter (fun a => ∀ p ∈ P, a ≡ res p [MOD p])
  let q := ∏ p ∈ P, p
  have hinj : (C : Set ℕ).InjOn (· / q) := by
    intro a ha b hb hdiv
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hq : a ≡ b [MOD q] := modEq_primeProduct hP
      (fun p hp => (ha' p hp).trans (hb' p hp).symm)
    change a % q = b % q at hq
    nlinarith [Nat.mod_add_div a q, Nat.mod_add_div b q]
  change C.card ≤ M / q + 1
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : C.image (· / q) ⊆ Finset.range (M / q + 1) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_range.mpr
    have hbM : b < M := Finset.mem_range.mp (hA (Finset.mem_filter.mp hb).1)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hbM.le)
  simpa using Finset.card_le_card hsub

open Classical in
/-- If each prime has a majority class, at least a quarter of the points meet
at least one quarter of the prescribed congruences. -/
theorem card_heavy_points {A P : Finset ℕ} (res : ℕ → ℕ) (hP : P.Nonempty)
    (h : ∀ p ∈ P, A.card ≤ 2 * (A.filter (fun a => a ≡ res p [MOD p])).card) :
    A.card ≤ 4 * (A.filter
      (fun a => P.card / 4 ≤ (P.filter (fun p => a ≡ res p [MOD p])).card)).card := by
  classical
  let k := P.card / 4
  let count := fun a => (P.filter (fun p => a ≡ res p [MOD p])).card
  let good := A.filter (fun a => k ≤ count a)
  have hupper (a : ℕ) : count a ≤ (if a ∈ good then P.card else 0) + k
      ∨ a ∉ A := by
    by_cases ha : a ∈ A
    · left
      by_cases hgood : a ∈ good
      · rw [ite_eq_left hgood]
        exact (Finset.card_filter_le _ _).trans (Nat.le_add_right _ _)
      · have hn : ¬ k ≤ count a := fun hh => hgood (Finset.mem_filter.mpr ⟨ha, hh⟩)
        simpa [hgood] using (le_of_lt (lt_of_not_ge hn))
    · exact Or.inr ha
  have hsumUpper :
      (∑ a ∈ A, count a) ≤ good.card * P.card + A.card * k := by
    calc
      _ ≤ ∑ a ∈ A, ((if a ∈ good then P.card else 0) + k) :=
        Finset.sum_le_sum fun a ha => (hupper a).resolve_right (by simpa using ha)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        have hfilter : A.filter (· ∈ good) = good :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
        simp [hfilter]
  have hsumLower : P.card * A.card ≤ 2 * (∑ a ∈ A, count a) := by
    have hh := Finset.sum_le_sum (s := P) h
    rw [← Finset.mul_sum] at hh
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    convert hh using 2
    conv_lhs =>
      simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter]
    conv_rhs =>
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hk : 4 * k ≤ P.card := Nat.mul_div_le _ _
  have hprod : P.card * A.card ≤ P.card * (4 * good.card) := by
    have h₁ := Nat.mul_le_mul_left 2 hsumUpper
    have h₂ := Nat.mul_le_mul_right A.card hk
    nlinarith
  exact Nat.le_of_mul_le_mul_left hprod hP.card_pos


open Classical in
/-- An elementary substitute for the finite entropy bound.
The points satisfying many majority congruences are covered by the residue
fibres for all selections of one quarter of the primes. -/
theorem card_le_of_majority_residues {M H : ℕ}
    (A : Finset ℕ) (hA : A ⊆ Finset.range M)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (res : ℕ → ℕ) (hH : 0 < H) (hle : ∀ p ∈ P, H ≤ p)
    (h : ∀ p ∈ P, A.card ≤ 2 * (A.filter (fun a => a ≡ res p [MOD p])).card) :
    A.card ≤ 4 * 2 ^ P.card * (M / H ^ (P.card / 4) + 1) := by
  classical
  let k := P.card / 4
  let good := A.filter
    (fun a => k ≤ (P.filter (fun p => a ≡ res p [MOD p])).card)
  let fiber := fun Q : Finset ℕ => A.filter (fun a => ∀ p ∈ Q, a ≡ res p [MOD p])
  have hcover : good ⊆ (P.powersetCard k).biUnion fiber := by
    intro a ha
    obtain ⟨haA, hka⟩ := Finset.mem_filter.mp ha
    obtain ⟨Q, hQa, hQcard⟩ := Finset.exists_subset_card_eq hka
    have hQP : Q ⊆ P := hQa.trans (Finset.filter_subset _ _)
    refine Finset.mem_biUnion.mpr ⟨Q, Finset.mem_powersetCard.mpr ⟨hQP, hQcard⟩,
      Finset.mem_filter.mpr ⟨haA, ?_⟩⟩
    intro p hp
    exact (Finset.mem_filter.mp (hQa hp)).2
  have hcount (Q : Finset ℕ) (hQ : Q ∈ P.powersetCard k) :
      (fiber Q).card ≤ M / H ^ k + 1 := by
    obtain ⟨hQP, hQcard⟩ := Finset.mem_powersetCard.mp hQ
    have hProd : H ^ k ≤ ∏ p ∈ Q, p := by
      rw [← hQcard, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun p hp => hle p (hQP hp))
    exact (card_common_residues_le A hA Q (fun p hp => hprime p (hQP hp)) res).trans
      (Nat.add_le_add_right (Nat.div_le_div_left hProd (pow_pos hH _)) 1)
  have hgood : good.card ≤ 2 ^ P.card * (M / H ^ k + 1) := calc
    _ ≤ ((P.powersetCard k).biUnion fiber).card := Finset.card_le_card hcover
    _ ≤ ∑ Q ∈ P.powersetCard k, (fiber Q).card := Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ P.powersetCard k, (M / H ^ k + 1) := Finset.sum_le_sum hcount
    _ = (P.powersetCard k).card * (M / H ^ k + 1) := by simp
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [← Finset.card_powerset]
      exact Finset.card_le_card (fun Q hQ => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hQ).1)
  exact (card_heavy_points res hP h).trans
    (by simpa [good, k, mul_assoc] using Nat.mul_le_mul_left 4 hgood)

end Erdos963
