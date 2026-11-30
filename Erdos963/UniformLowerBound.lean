import Erdos963.PaperDefinitions
import Erdos963.PositiveReduction

open scoped BigOperators

namespace Erdos963

/-- The number of points in a ratio-two interval starting at a member
of the set. Maximizing these counts gives the manuscript's maximum. -/
def anchoredBlock (P : Finset ℤ) (u : ℤ) : Finset ℤ :=
  P.filter fun x => u ≤ x ∧ x ≤ 2 * u

noncomputable def maxBlockMultiplicity (P : Finset ℤ) : ℕ :=
  P.sup fun u => (anchoredBlock P u).card

theorem anchoredBlock_card_le (P : Finset ℤ) {u : ℤ} (hu : u ∈ P) :
    (anchoredBlock P u).card ≤ maxBlockMultiplicity P :=
  Finset.le_sup (f := fun a => (anchoredBlock P a).card) hu

theorem maxBlockMultiplicity_pos (P : Finset ℤ) (hP : P.Nonempty)
    (hpos : ∀ a ∈ P, 0 < a) : 0 < maxBlockMultiplicity P := by
  obtain ⟨u, hu⟩ := hP
  have hm : u ∈ anchoredBlock P u :=
    Finset.mem_filter.mpr ⟨hu, le_rfl, by have := hpos u hu; omega⟩
  exact (Finset.card_pos.mpr ⟨u, hm⟩).trans_le (anchoredBlock_card_le _ hu)

/-- Every real-endpoint interval sees at most the maximum anchored count. -/
theorem real_block_card_le (P : Finset ℤ) (u : ℝ) :
    (P.filter (fun x : ℤ => (x : ℝ) ∈ Set.Icc u (2 * u))).card ≤ maxBlockMultiplicity P := by
  classical
  let C := P.filter (fun x : ℤ => (x : ℝ) ∈ Set.Icc u (2 * u))
  change C.card ≤ maxBlockMultiplicity P
  by_cases hC : C.Nonempty
  · let v := C.min' hC
    have hv := Finset.mem_filter.mp (C.min'_mem hC)
    have hsub : C ⊆ anchoredBlock P v := by
      intro x hx
      have hh := Finset.mem_filter.mp hx
      have hlow : v ≤ x := C.min'_le x hx
      have hhigh : (x : ℝ) ≤ 2 * (v : ℝ) := by linarith [hh.2.2, hv.2.1]
      exact Finset.mem_filter.mpr ⟨hh.1, hlow, by exact_mod_cast hhigh⟩
    exact (Finset.card_le_card hsub).trans (anchoredBlock_card_le P hv.1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
    simp

/-- The maximum over all positive real left endpoints is attained. -/
theorem exists_real_block_card_eq (P : Finset ℤ) (hP : P.Nonempty)
    (hpos : ∀ a ∈ P, 0 < a) :
    ∃ u : ℝ, 0 < u ∧
      (P.filter (fun x : ℤ => (x : ℝ) ∈ Set.Icc u (2 * u))).card =
        maxBlockMultiplicity P := by
  classical
  obtain ⟨u, hu, he⟩ :=
    Finset.exists_mem_eq_sup P hP (fun v => (anchoredBlock P v).card)
  refine ⟨(u : ℝ), by exact_mod_cast hpos u hu, ?_⟩
  have hr :
      P.filter (fun x : ℤ => (x : ℝ) ∈ Set.Icc (u : ℝ) (2 * (u : ℝ))) =
        anchoredBlock P u := by
    ext x
    simp only [anchoredBlock, Finset.mem_filter, Set.mem_Icc]
    norm_cast
  rw [hr]
  exact he.symm

/-- The finite natural-number form of the dispersed branch, with each
dissociated subset expressed by its signed-relation property. -/
def DispersionBranch : Prop :=
  ∀ (P : Finset ℕ), P.Nonempty → (∀ a ∈ P, 0 < a) →
    (∀ u ∈ P, 64 * (P.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ P.card) →
    ∃ B ⊆ P, Nat.log 2 P.card + 1 ≤ B.card ∧
      SignedDissociated (fun b : B => (b.val : ℝ))

/-- Cardinal version of the single-block bound. -/
def SingleBlockBranch : Prop :=
  ∀ (Q : Finset ℤ) (d : ℕ) (u : ℝ), 0 < u →
    (∀ a ∈ Q, (a : ℝ) ∈ Set.Icc u (2 * u)) →
    (∀ B ⊆ Q, AddDissociated (B : Set ℤ) → B.card ≤ d) →
    Q.card < 4 * (2 : ℕ) ^ d

private theorem signedNat_dissociated_intImage (B : Finset ℕ)
    (hB : SignedDissociated (fun b : B => (b.val : ℝ))) :
    AddDissociated ((B.image Int.ofNat) : Set ℤ) := by
  classical
  let g : B → ℤ := fun b => (b.val : ℤ)
  let j : B → ℝ := fun b => (b.val : ℝ)
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (Int.ofNat_inj.mp he)
  have hj : Function.Injective j := fun _ _ he => Subtype.ext (Nat.cast_inj.mp he)
  have hrel (S T : Finset B) :
      (∑ x ∈ S, j x) = (∑ x ∈ T, j x) ↔
        (∑ x ∈ S, g x) = (∑ x ∈ T, g x) := by
    have hcast (a : B) : (g a : ℝ) = j a := by simp [g, j]
    constructor
    · intro he
      apply (Int.cast_inj (α := ℝ)).mp
      simpa only [Int.cast_sum, hcast] using he
    · intro he
      simpa only [Int.cast_sum, hcast] using
        congrArg (fun t : ℤ => (t : ℝ)) he
  have hd := Erdos.Problem963.addDissociated_image_of_subset_sum_reflection
    j g hj hg hrel Finset.univ hB.image
  have hset : Finset.univ.image g = B.image Int.ofNat := by
    ext x
    simp only [g, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop]
    rfl
  simpa only [hset] using hd

private theorem positive_nat_model (P : Finset ℤ) (hpos : ∀ a ∈ P, 0 < a) :
    ∃ B : Finset ℕ, B.image Int.ofNat = P ∧ B.card = P.card ∧
      (∀ a ∈ B, 0 < a) := by
  classical
  let B := P.image Int.toNat
  have hcast (a : ℤ) (ha : a ∈ P) : (a.toNat : ℤ) = a :=
    Int.toNat_of_nonneg (hpos a ha).le
  have hP : B.image Int.ofNat = P := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      change (b.toNat : ℤ) ∈ P
      rwa [hcast b hb]
    · intro hx
      exact ⟨x.toNat, Finset.mem_image_of_mem _ hx, hcast x hx⟩
  have hcard : B.card = P.card := by
    rw [← hP, Finset.card_image_of_injective _ Int.ofNat_injective]
  refine ⟨B, hP, hcard, ?_⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  have h := hpos b hb
  omega

theorem rank_of_dispersion (hbranch : DispersionBranch) (P : Finset ℤ)
    (hP : P.Nonempty) (hpos : ∀ a ∈ P, 0 < a)
    (hdisp : 64 * maxBlockMultiplicity P ≤ P.card) :
    Nat.log 2 P.card + 1 ≤ r P := by
  classical
  obtain ⟨B, hcast, hcard, hB⟩ := positive_nat_model P hpos
  have hb : B.Nonempty := Finset.card_pos.mp (by rwa [hcard, Finset.card_pos])
  have hd (u : ℕ) (hu : u ∈ B) :
      64 * (B.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ B.card := by
    let C := B.filter (fun a => u ≤ a ∧ a ≤ 2 * u)
    have hucast : (u : ℤ) ∈ P := hcast ▸ Finset.mem_image_of_mem _ hu
    have hsub : C.image Int.ofNat ⊆ anchoredBlock P (u : ℤ) := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨haB, hau, ha2⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hcast ▸ Finset.mem_image_of_mem _ haB, ?_, ?_⟩
      · change (u : ℤ) ≤ (a : ℤ)
        exact_mod_cast hau
      · change (a : ℤ) ≤ 2 * (u : ℤ)
        exact_mod_cast ha2
    have hh := (Finset.card_le_card hsub).trans (anchoredBlock_card_le _ hucast)
    rw [Finset.card_image_of_injective _ Int.ofNat_injective] at hh
    exact (Nat.mul_le_mul_left 64 hh).trans (hcard.symm ▸ hdisp)
  obtain ⟨S, hSB, hs, hD⟩ := hbranch B hb hB hd
  have hSI : S.image Int.ofNat ⊆ P := hcast ▸ Finset.image_subset_image hSB
  have hr := card_le_r hSI (signedNat_dissociated_intImage S hD)
  rw [Finset.card_image_of_injective _ Int.ofNat_injective] at hr
  exact (hcard ▸ hs).trans hr

private theorem integer_uniform_card_lt (hblock : SingleBlockBranch)
    (hbranch : DispersionBranch) (P : Finset ℤ) (hpos : ∀ a ∈ P, 0 < a) :
    P.card < 2 ^ (r P + 8) := by
  classical
  by_cases hP : P.Nonempty
  · by_cases hd : 64 * maxBlockMultiplicity P ≤ P.card
    · have hh := rank_of_dispersion hbranch P hP hpos hd
      have hpow : (2 : ℕ) ^ (Nat.log 2 P.card).succ ≤ 2 ^ (r P + 8) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.lt_pow_succ_log_self (by decide) _).trans_le hpow
    · obtain ⟨u, hu, heq⟩ := exists_real_block_card_eq P hP hpos
      let Q := P.filter (fun x : ℤ => (x : ℝ) ∈ Set.Icc u (2 * u))
      have hQP : Q ⊆ P := Finset.filter_subset _ _
      have hQ : Q.card < 4 * (2 : ℕ) ^ r P :=
        hblock Q (r P) u hu (fun _ hx => (Finset.mem_filter.mp hx).2)
          (fun _ hB hD => card_le_r (hB.trans hQP) hD)
      change Q.card = maxBlockMultiplicity P at heq
      have hcard : P.card < 64 * Q.card := by omega
      calc
        _ < 64 * Q.card := hcard
        _ ≤ 64 * (4 * 2 ^ r P) := Nat.mul_le_mul_left _ hQ.le
        _ = _ := by
          rw [pow_add, ← Nat.mul_assoc, show (64 : ℕ) * 4 = 2 ^ 8 by decide, Nat.mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP]
    exact pow_pos (by decide : 0 < (2 : ℕ)) _

/-- Theorem 1.2 after the two branch theorems. -/
theorem uniform_lower_bound_of_branches (hblock : SingleBlockBranch)
    (hbranch : DispersionBranch) {n : ℕ} (hn : 0 < n) :
    Nat.log 2 n - 8 ≤ f n := by
  obtain ⟨A, hcard, hAr⟩ := exists_rank_minimizer n
  obtain ⟨P, hpos, hAP, _, h⟩ := exists_positive_integer_reduction A
  have hmono : r P ≤ r A := by
    apply r_le
    intro B hBP hB
    obtain ⟨S, hSA, hD, he⟩ := h B hBP hB
    rw [← he]
    exact card_le_r hSA hD
  have hP := integer_uniform_card_lt hblock hbranch P hpos
  have hpow : (2 : ℕ) ^ (r P + 8) ≤ 2 ^ (r A + 8) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hmono 8)
  have hh : n < 2 ^ (r A + 9) := by
    rw [show r A + 9 = (r A + 8) + 1 by omega, pow_succ]
    have := hP.trans_le hpow
    omega
  have hl := Nat.log_lt_of_lt_pow hn.ne' hh
  omega

end Erdos963
