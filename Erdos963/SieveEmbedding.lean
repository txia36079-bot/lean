import Mathlib
import OAI.NumberTheory.Ostmann.Preliminaries.AdditiveSieveProof

open scoped BigOperators ComplexConjugate

namespace Erdos963

/-- The finite averaging step for a translate of the label set. -/
theorem exists_translate_subset {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (V A : Finset G) (h : (Aᶜ : Finset G).card * V.card < Fintype.card G) :
    ∃ c : G, ∀ v ∈ V, c + v ∈ A := by
  let bad := (Aᶜ.product V).image fun t => t.1 - t.2
  have hbad : bad.card < (Finset.univ : Finset G).card := by
    calc
      bad.card ≤ (Aᶜ.product V).card := Finset.card_image_le
      _ = (Aᶜ : Finset G).card * V.card := Finset.card_product _ _
      _ < _ := by simpa using h
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨c, fun v hv => ?_⟩
  by_contra ha
  apply hc
  refine Finset.mem_image.mpr ⟨(c + v, v), Finset.mem_product.mpr ⟨?_, hv⟩, ?_⟩
  · simpa using ha
  · simp

private lemma char_conj {p : ℕ} [NeZero p] (a : ZMod p) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv]

private lemma char_orthogonal {p : ℕ} [NeZero p] (a : ZMod p) :
    (∑ r : ZMod p, ZMod.stdAddChar (r * a)) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · simpa only [AddChar.mulShift_apply, mul_comm _ a] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

noncomputable def residueFourier {p : ℕ} [NeZero p]
    (f : ZMod p → ℝ) (r : ZMod p) : ℂ :=
  ∑ a : ZMod p, (f a : ℂ) * ZMod.stdAddChar (r * a)

private lemma residueFourier_zero {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    residueFourier f 0 = ((∑ a, f a : ℝ) : ℂ) := by
  simp [residueFourier]

/-- Parseval with the counting measure and unnormalized Fourier coefficients. -/
theorem residue_parseval {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (∑ r : ZMod p, ‖residueFourier f r‖ ^ 2) = (p : ℝ) * ∑ a, (f a) ^ 2 := by
  classical
  suffices h :
      (∑ r : ZMod p, residueFourier f r * conj (residueFourier f r)) =
        (p : ℂ) * ∑ a, ((f a : ℝ) : ℂ) ^ 2 by
    have hh := congrArg Complex.re h
    simpa [Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow,
      ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] using hh
  unfold residueFourier
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, char_conj, Finset.sum_mul, Finset.mul_sum]
  have hterm (r a b : ZMod p) :
      ((f a : ℝ) : ℂ) * ZMod.stdAddChar (r * a) *
          (((f b : ℝ) : ℂ) * ZMod.stdAddChar (-(r * b))) =
        ((f a : ℝ) : ℂ) * ((f b : ℝ) : ℂ) * ZMod.stdAddChar (r * (a - b)) := by
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : ZMod p, ∑ b : ZMod p,
        ((f a : ℝ) : ℂ) * ((f b : ℝ) : ℂ) * ∑ r : ZMod p, ZMod.stdAddChar (r * (a - b)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp only [char_orthogonal, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      apply Finset.sum_congr rfl
      intro a ha
      ring

/-- The nonzero Fourier energy bounds the fraction of missing residue classes. -/
theorem missing_residue_energy {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (((Finset.univ.filter fun a => f a = 0).card : ℝ) / p) * (∑ a, f a) ^ 2 ≤
      ∑ r ∈ (Finset.univ.erase (0 : ZMod p)), ‖residueFourier f r‖ ^ 2 := by
  classical
  let μ : ℝ := (∑ a, f a) / p
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hvar :
      (p : ℝ) * ∑ a, (f a - μ) ^ 2 =
        (p : ℝ) * (∑ a, (f a) ^ 2) - (∑ a, f a) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [← Finset.mul_sum, ← Finset.sum_mul, μ, ZMod.card]
    field_simp
    ring
  have hfilter :
      (((Finset.univ.filter fun a => f a = 0).card : ℝ) * μ ^ 2) ≤
        ∑ a, (f a - μ) ^ 2 := by
    calc
      _ = ∑ a ∈ Finset.univ.filter (fun a => f a = 0), (f a - μ) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro a ha
        simp [(Finset.mem_filter.mp ha).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left hfilter hp.le
  rw [hvar, ← residue_parseval f] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
    residueFourier_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have heq : (p : ℝ) * (((Finset.univ.filter fun a => f a = 0).card : ℝ) * μ ^ 2) =
      (((Finset.univ.filter fun a => f a = 0).card : ℝ) / p) * (∑ a, f a) ^ 2 := by
    dsimp [μ]
    field_simp
  rw [heq] at h
  linarith


open OAI.Ostmann in
private theorem reducedNumerator_iff {p k : ℕ} (hp : p.Prime) :
    k ∈ reducedNumerators p ↔ k < p ∧ k ≠ 0 := by
  simp only [reducedNumerators, Finset.mem_filter, Finset.mem_range]
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  constructor
  · rintro ⟨hk, hd⟩
    exact ⟨hk, fun h => hd (h ▸ dvd_zero p)⟩
  · rintro ⟨hk, hz⟩
    exact ⟨hk, fun hd => (not_le_of_gt hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)⟩

noncomputable def residueCounts {p M : ℕ} (A : Finset (Fin M)) (J : ℤ)
    (a : ZMod p) : ℝ :=
  ∑ i ∈ A, if ((J + (i.val : ℤ) : ℤ) : ZMod p) = a then 1 else 0

private theorem sum_residueCounts {p M : ℕ} [NeZero p] (A : Finset (Fin M)) (J : ℤ) :
    (∑ a : ZMod p, residueCounts A J a) = (A.card : ℝ) := by
  classical
  simp only [residueCounts]
  rw [Finset.sum_comm]
  simp

private theorem residueFourier_counts {p M : ℕ} [NeZero p]
    (A : Finset (Fin M)) (J : ℤ) (r : ZMod p) :
    residueFourier (residueCounts A J) r =
      ∑ i ∈ A, ZMod.stdAddChar (r * ((J + (i.val : ℤ) : ℤ) : ZMod p)) := by
  classical
  simp only [residueFourier, residueCounts, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [apply_ite Complex.ofReal, ite_mul]

open OAI.Ostmann in
private theorem periodFourier_eq_largeSieve {p M : ℕ} [NeZero p] (A : Finset (Fin M))
    (J : ℤ) (r : ZMod p) :
    residueFourier (residueCounts A J) r =
      additiveSieveSum (fun i => if i ∈ A then 1 else 0) J p r.val := by
  classical
  rw [residueFourier_counts]
  simp only [additiveSieveSum, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro i hi
  have hcast :
      r * ((J + (i.val : ℤ) : ℤ) : ZMod p) =
        (Int.cast (R := ZMod p) ((r.val : ℤ) * (J + (i.val : ℤ)))) := by simp
  calc
    _ = ZMod.stdAddChar (Int.cast (R := ZMod p) ((r.val : ℤ) * (J + (i.val : ℤ)))) :=
      congrArg ZMod.stdAddChar hcast
    _ = _ := ?_
  rw [ZMod.stdAddChar_coe]
  unfold sieveAdditivePhase
  push_cast
  congr 1
  ring

noncomputable def missingResidueCount {M : ℕ} (A : Finset (Fin M)) (J : ℤ)
    (p : ℕ) : ℕ :=
  if hp : p = 0 then 0 else
    letI : NeZero p := ⟨hp⟩
    (Finset.univ.filter fun a : ZMod p => residueCounts A J a = 0).card

theorem missingResidueCount_eq {M p : ℕ} [NeZero p] (A : Finset (Fin M)) (J : ℤ) :
    missingResidueCount A J p =
      (Finset.univ.filter fun a : ZMod p => residueCounts A J a = 0).card := by
  unfold missingResidueCount
  rw [dite_eq_right (NeZero.ne p)]

set_option maxHeartbeats 500000 in
open OAI.Ostmann in
/-- The exact missing-residue inequality used in the second step of Theorem 4.2.
The interval is represented by the integers `J, ..., J + M - 1`. -/
theorem sum_missing_residues_le_largeSieve {M Q : ℕ}
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (A : Finset (Fin M)) (J : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q) :
    (∑ p ∈ P,
      ((missingResidueCount A J p : ℝ) / p) *
        (A.card : ℝ) ^ 2) ≤ ((M : ℝ) + (Q : ℝ) ^ 2) * A.card := by
  classical
  let c : Fin M → ℂ := fun i => if i ∈ A then 1 else 0
  have hsum : (∑ i, ‖c i‖ ^ 2) = (A.card : ℝ) := by
    simp [c, apply_ite norm, apply_ite (fun x : ℝ => x ^ 2)]
  have hlocal (p : ℕ) (hp : p ∈ P) :
      ((missingResidueCount A J p : ℝ) / p) *
        (A.card : ℝ) ^ 2 ≤
          ∑ k ∈ reducedNumerators p, ‖additiveSieveSum c J p k‖ ^ 2 := by
    let : NeZero p := ⟨(hP p hp).1.ne_zero⟩
    have henergy := missing_residue_energy (residueCounts (p := p) A J)
    rw [missingResidueCount_eq]
    rw [sum_residueCounts] at henergy
    refine henergy.trans_eq ?_
    apply Finset.sum_bij (fun r _ => r.val)
    · intro r hr
      refine reducedNumerator_iff (hP p hp).1 |>.mpr ⟨ZMod.val_lt r, ?_⟩
      intro h
      exact (Finset.mem_erase.mp hr).1 ((ZMod.val_eq_zero r).mp h)
    · exact fun r _ s _ h => ZMod.val_injective p h
    · intro k hk
      obtain ⟨hklt, hk0⟩ := (reducedNumerator_iff (hP p hp).1).mp hk
      refine ⟨(k : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        ZMod.val_natCast_of_lt hklt⟩
      intro h
      exact hk0 (by simpa [ZMod.val_natCast_of_lt hklt] using congrArg ZMod.val h)
    · intro r hr
      rw [periodFourier_eq_largeSieve]
  calc
    _ ≤ ∑ p ∈ P, ∑ k ∈ reducedNumerators p, ‖additiveSieveSum c J p k‖ ^ 2 :=
      Finset.sum_le_sum hlocal
    _ ≤ ∑ p ∈ Finset.Icc 1 Q, ∑ k ∈ reducedNumerators p, ‖additiveSieveSum c J p k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_Icc.mpr ⟨(hP p hp).1.one_le, (hP p hp).2⟩)
        (fun p _ _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    _ ≤ _ := by simpa only [hsum] using publishedAdditiveLargeSieve M Q hM hQ J c


/-- A translate of every label is represented by a point of the specified interval subset. -/
def RepresentsTranslate {M g : ℕ} (A : Finset (Fin M)) (J : ℤ) (p : ℕ)
    (v : Fin g → ℕ) : Prop :=
  ∃ c : ZMod p, ∀ i, ∃ j ∈ A, ((J + (j.val : ℤ) : ℤ) : ZMod p) = c + (v i : ZMod p)

theorem representsTranslate_of_missingResidueCount_mul_lt {M p g : ℕ} [NeZero p]
    (A : Finset (Fin M)) (J : ℤ) (v : Fin g → ℕ)
    (h : missingResidueCount A J p * g < p) :
    RepresentsTranslate A J p v := by
  classical
  let f : Fin M → ZMod p := fun i => ((J + (i.val : ℤ) : ℤ) : ZMod p)
  let D := A.image f
  let V := Finset.univ.image (fun i => (v i : ZMod p))
  have hD : Dᶜ = Finset.univ.filter (fun a => residueCounts A J a = 0) := by
    ext a
    simp only [D, Finset.mem_compl, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [residueCounts]
    constructor
    · intro h
      apply Finset.sum_eq_zero
      intro i hi
      have hne : f i ≠ a := fun he => h ⟨i, hi, he⟩
      simp [f] at hne
      simp [hne]
    · intro hz he
      obtain ⟨i, hi, he⟩ := he
      have hnon (j : Fin M) :
          0 ≤ (if ((J + (j.val : ℤ) : ℤ) : ZMod p) = a then (1 : ℝ) else 0) := by
        split <;> norm_num
      have hle := Finset.single_le_sum (fun j hj => hnon j) hi
      change ((if f i = a then (1 : ℝ) else 0) : ℝ) ≤ _ at hle
      rw [ite_eq_left he, hz] at hle
      norm_num at hle
  have hcardV : V.card ≤ g := by
    exact Finset.card_image_le.trans (by simp)
  have hcount : (Dᶜ : Finset (ZMod p)).card = missingResidueCount A J p := by
    rw [hD, missingResidueCount_eq]
  obtain ⟨c, hc⟩ := exists_translate_subset V D (by
    simpa [hcount, ZMod.card] using (Nat.mul_le_mul_left _ hcardV).trans_lt h)
  exact ⟨c, fun i => Finset.mem_image.mp (hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

open Classical in
/-- Most allowed primes admit a translate once the large-sieve error is small enough. -/
theorem half_primes_represent_translate {M Q g : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (A : Finset (Fin M)) (J : ℤ) (hA : A.Nonempty)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q)
    (v : Fin g → ℕ) (hg : 0 < g)
    (hbudget : 2 * (g : ℝ) * ((M : ℝ) + (Q : ℝ) ^ 2) < (P.card : ℝ) * A.card) :
    P.card ≤ 2 * (P.filter (fun p => RepresentsTranslate A J p v)).card := by
  classical
  let bad := P.filter (fun p => ¬ RepresentsTranslate A J p v)
  have hsieve := sum_missing_residues_le_largeSieve hM hQ A J P hP
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hb (p : ℕ) (hp : p ∈ bad) :
      (1 : ℝ) / g ≤ (missingResidueCount A J p : ℝ) / p := by
    obtain ⟨hmem, hno⟩ := Finset.mem_filter.mp hp
    have hpprime := (hP p hmem).1
    let : NeZero p := ⟨hpprime.ne_zero⟩
    have hn : p ≤ missingResidueCount A J p * g :=
      le_of_not_gt (fun h => hno (representsTranslate_of_missingResidueCount_mul_lt A J v h))
    apply (div_le_div_iff₀ hgpos (by exact_mod_cast hpprime.pos)).mpr
    simpa [mul_comm] using (show (p : ℝ) ≤ ((missingResidueCount A J p : ℕ) : ℝ) * g
      by exact_mod_cast hn)
  have hbad :
      (bad.card : ℝ) * ((1 : ℝ) / g * (A.card : ℝ) ^ 2) ≤
        ((M : ℝ) + (Q : ℝ) ^ 2) * A.card := calc
    _ = ∑ _p ∈ bad, (1 : ℝ) / g * (A.card : ℝ) ^ 2 := by simp
    _ ≤ ∑ p ∈ bad, ((missingResidueCount A J p : ℝ) / p) * (A.card : ℝ) ^ 2 :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hb p hp) (sq_nonneg _)
    _ ≤ ∑ p ∈ P, ((missingResidueCount A J p : ℝ) / p) * (A.card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by positivity)
    _ ≤ _ := hsieve
  have hbad' : (bad.card : ℝ) * (A.card : ℝ) ≤ (g : ℝ) * ((M : ℝ) + (Q : ℝ) ^ 2) := by
    apply (mul_le_mul_iff_of_pos_right hApos).mp
    have h := mul_le_mul_of_nonneg_left hbad hgpos.le
    have hid : (g : ℝ) * ((bad.card : ℝ) * (1 / (g : ℝ) * (A.card : ℝ) ^ 2)) =
        (bad.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) := by field_simp
    rw [hid] at h
    simpa [mul_assoc] using h
  have ht : (2 * (bad.card : ℝ)) * (A.card : ℝ) < (P.card : ℝ) * A.card := by
    linarith
  have ht' : (2 * bad.card : ℕ) < P.card := by
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hApos).mp ht
  have hcards := Finset.card_filter_add_card_filter_not
    (s := P) (p := fun p => RepresentsTranslate A J p v)
  change _ + bad.card = _ at hcards
  omega

end Erdos963
