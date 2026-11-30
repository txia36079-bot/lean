import Erdos963.Projection
import Erdos963.MarkedProjection

open scoped BigOperators

namespace Erdos963

private theorem abs_le_natAbsSum (P : Finset ℤ) {a : ℤ} (ha : a ∈ P) :
    a.natAbs ≤ ∑ i ∈ P, i.natAbs :=
  Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) ha

private theorem exists_projection_prime (P : Finset ℤ) :
    ∃ q : ℕ, q.Prime ∧ P.card ≤ q ∧ (P : Set ℤ).InjOn (fun x : ℤ => (x : ZMod q)) := by
  let T := ∑ a ∈ P, a.natAbs
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (2 * T + P.card + 1)
  refine ⟨q, hp, by omega, ?_⟩
  intro a ha b hb heq
  apply sub_eq_zero.mp
  have hd : (q : ℤ) ∣ a - b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by simpa using sub_eq_zero.mpr heq)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  have h₁ := Int.natAbs_sub_le a b
  have h₂ := abs_le_natAbsSum P ha
  have h₃ := abs_le_natAbsSum P hb
  change a.natAbs ≤ T at h₂
  change b.natAbs ≤ T at h₃
  simpa using (show (a - b).natAbs < q by omega)

/-- The finite-prime projection gives all the witnesses for the doubly marked
projection, with one quarter of the bins occupied. -/
theorem exists_markedProjection_intCast (P : Finset ℤ) (hP : P.Nonempty) {u : ℝ}
    (hu : 0 < u) (hblock : ∀ a ∈ P, (a : ℝ) ∈ Set.Icc u (2 * u)) :
    Nonempty (MarkedProjection (P.image (fun a : ℤ => (a : ℝ))) u 4) := by
  classical
  obtain ⟨q, hq, hlarge, hinj⟩ := exists_projection_prime P
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨f, hf⟩ := exists_dense_projection P hP hlarge hinj
  let m := P.card
  let S := P.image (projectionBin m f)
  have hS (z : ℕ) (hz : z ∈ S) : ∃ a ∈ P, projectionBin m f a = z :=
    Finset.mem_image.mp hz
  let a (z : ℕ) : ℤ := if hz : z ∈ S then (hS z hz).choose else 0
  have ha (z : ℕ) (hz : z ∈ S) : a z ∈ P ∧ projectionBin m f (a z) = z := by
    rw [show a z = (hS z hz).choose by simp [a, hz]]
    exact (hS z hz).choose_spec
  let r (z : ℕ) := (f * (a z : ZMod q)).val
  have hmultiple (z : ℕ) : (q : ℤ) ∣ (f.val : ℤ) * a z - (r z : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    simp [r]
  let k (z : ℕ) := (hmultiple z).choose
  let θ := (f.val : ℝ) / (q : ℝ)
  let ρ (z : ℕ) := (m : ℝ) * (r z : ℝ) / (q : ℝ) - (z : ℝ)
  let w (z : ℕ) := ((a z : ℝ) - u) / u
  let A := P.image (fun a : ℤ => (a : ℝ))
  have hcard : A.card = m := Finset.card_image_of_injective _ Int.cast_injective
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  refine ⟨⟨S, fun z => (a z : ℝ), θ, ρ, w, k, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [Finset.mem_range, hcard, ← (ha z hz).2]
    exact projectionBin_lt hP.card_pos _ _
  · rw [hcard]
    exact hf
  · intro z hz
    exact Finset.mem_image_of_mem _ (ha z hz).1
  · intro z hz
    refine ⟨?_, ?_⟩
    · have hzdiv : m * r z / q = z := (ha z hz).2
      have h₁ : z * q ≤ m * r z := by
        conv_lhs => rw [← hzdiv]
        exact Nat.div_mul_le_self _ _
      have h₂ : m * r z < (z + 1) * q :=
        (Nat.div_lt_iff_lt_mul hq.pos).mp (by omega)
      have hl : (z : ℝ) * q ≤ (m : ℝ) * (r z : ℝ) := by exact_mod_cast h₁
      have hh : (m : ℝ) * (r z : ℝ) < ((z : ℝ) + 1) * q := by exact_mod_cast h₂
      exact ⟨sub_nonneg.mpr ((le_div_iff₀ hqR).mpr hl),
        sub_le_iff_le_add'.mpr ((div_le_iff₀ hqR).mpr hh.le)⟩
    · have hh := hblock (a z) (ha z hz).1
      exact ⟨div_nonneg (sub_nonneg.mpr hh.1) hu.le,
        (div_le_iff₀ hu).mpr (by linarith [hh.2])⟩
  · intro z hz
    dsimp [w]
    field_simp
    ring
  · intro z hz
    rw [hcard]
    have hc : (f.val : ℝ) * (a z : ℝ) - (r z : ℝ) = (q : ℝ) * (k z : ℝ) := by
      exact_mod_cast (hmultiple z).choose_spec
    dsimp [θ, ρ]
    field_simp
    linear_combination -(m : ℝ) * hc

/-- The local theorem gives the single-block result on integer sets. -/
theorem exists_dissociated_intBlock_of_localBound (hlocal : LocalBound42 4) :
    ∃ (C : ℝ) (N : ℕ), ∀ (P : Finset ℤ) (u : ℝ), N ≤ P.card → 0 < u →
      (∀ a ∈ P, (a : ℝ) ∈ Set.Icc u (2 * u)) →
      ∃ B ⊆ P, AddDissociated (B : Set ℤ) ∧ blockLowerBound P.card - C ≤ (B.card : ℝ) := by
  classical
  obtain ⟨C, N, h⟩ := exists_dissociated_of_localBound_and_projection hlocal
  refine ⟨C, max 1 N, ?_⟩
  intro P u hP hu hbox
  let f : ℤ → ℝ := fun a => a
  have hf : Function.Injective f := Int.cast_injective
  have hcard : (P.image f).card = P.card := Finset.card_image_of_injective _ hf
  have hnon : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q⟩ := exists_markedProjection_intCast P hnon hu hbox
  obtain ⟨D, hD, hd, hsize⟩ := h (P.image f) u (by rw [hcard]; omega) hu Q
  obtain ⟨B, hBP, rfl⟩ := Finset.subset_image_iff.mp hD
  refine ⟨B, hBP, ?_, ?_⟩
  · intro S hS T hT he
    have hSD : (S.image f : Set ℝ) ⊆ (B.image f : Finset ℝ) := by
      exact Finset.coe_subset.mpr (Finset.image_subset_image (Finset.coe_subset.mp hS))
    have hTD : (T.image f : Set ℝ) ⊆ (B.image f : Finset ℝ) := by
      exact Finset.coe_subset.mpr (Finset.image_subset_image (Finset.coe_subset.mp hT))
    apply (Finset.image_inj hf).mp
    apply hd hSD hTD
    simp only [Finset.sum_image (fun i _ j _ hh => hf hh), f]
    change S.sum id = T.sum id at he
    simpa only [Int.cast_sum, id_eq] using congrArg (fun x : ℤ => (x : ℝ)) he
  · simpa only [hcard, Finset.card_image_of_injective B hf] using hsize

end Erdos963
