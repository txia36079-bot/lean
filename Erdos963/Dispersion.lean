import Erdos963.DyadicBlocks
import Erdos963.DispersionBlocks
import Erdos963.DispersionBudget
import Erdos963.CircleHitting

open scoped BigOperators

namespace Erdos963

private theorem exists_natural_sd_subset {ι : Type*} [Fintype ι] {P : Finset ℕ}
    (z : ι → ℕ) (hz : ∀ i, z i ∈ P) (hd : SignedDissociated (fun i => (z i : ℝ))) :
    ∃ B ⊆ P, B.card = Fintype.card ι ∧ SignedDissociated (fun b : B => (b.val : ℝ)) := by
  classical
  let B := Finset.univ.image z
  have hzInj : Function.Injective z := fun _ _ h => hd.injective (congrArg (fun n : ℕ => (n : ℝ)) h)
  have hB : B ⊆ P := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact hz i
  have hcard : B.card = Fintype.card ι := by
    rw [show B = Finset.univ.image z by rfl, Finset.card_image_of_injective _ hzInj,
      Finset.card_univ]
  refine ⟨B, hB, hcard, signedDissociated_of_injective_image
    (Nat.cast_injective.comp Subtype.val_injective) ?_⟩
  have heq : Finset.univ.image (fun b : B => (b.val : ℝ)) =
      Finset.univ.image (fun i => (z i : ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.property
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg (fun n : ℕ => (n : ℝ)) hi⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      let b : B := ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  rw [heq]
  exact hd.image

private theorem dispersion_low_witness {h : ℕ} (i : Fin h) (j : Fin 3) {a : ℕ} {θ : ℝ}
    (ha : a • (dispersionLowMultiplier h i j • (θ : UnitAddCircle)) ∈
      arc (dispersionLowCenter i.val j) (dispersionLowLength h i j)) :
    ∃ t : ℤ, (cyclicMod i.val j : ℤ) ∣ t - (cyclicResid i.val j : ℤ) ∧
      |(cyclicScale h j : ℝ) * θ * (a : ℝ) - (t : ℝ)| < cyclicEta h 1 i.val := by
  let M := cyclicMod i.val j
  let d := dispersionLowMultiplier h i j
  let r := cyclicResid i.val j
  let ε := cyclicEta h 1 i.val
  have ha' : (((a : ℝ) * ((d : ℝ) * θ)) : UnitAddCircle) ∈
      arc (((r : ℝ) / M : ℝ) : UnitAddCircle) (2 * ε / M) := by
    rw [← AddCircle.coe_nsmul (1 : ℝ), ← AddCircle.coe_nsmul (1 : ℝ)] at ha
    simpa [M, r, ε, d, dispersionLowLength, dispersionLowCenter, nsmul_eq_mul] using ha
  obtain ⟨t, hcongr, ht⟩ := exists_arc_integer (cyclicMod_pos i.val j) ha'
  refine ⟨t, hcongr, ?_⟩
  have hprod : (d : ℝ) * (M : ℝ) = (cyclicScale h j : ℝ) := by
    exact_mod_cast dispersionLowMultiplier_mul h i j
  have heq : (M : ℝ) * ((a : ℝ) * ((d : ℝ) * θ)) =
      (cyclicScale h j : ℝ) * θ * (a : ℝ) := by rw [← hprod]; ring
  rwa [heq] at ht

private theorem dispersion_terminal_witness {h : ℕ} (j : Fin 3) {a : ℕ} {θ : ℝ}
    (ha : a • (θ : UnitAddCircle) ∈ arc 0 (dispersionTerminalLength h j)) :
    ∃ t : ℤ, (cyclicScale h j : ℤ) ∣ t ∧
      |(cyclicScale h j : ℝ) * θ * (a : ℝ) - (t : ℝ)| < 1 / (4 * (64 : ℝ)) := by
  let Q := cyclicScale h j
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast cyclicScale_pos h j
  have hArc : (((a : ℝ) * θ) : UnitAddCircle) ∈ arc ((0 : ℝ) : UnitAddCircle)
      (1 / (128 * (Q : ℝ))) := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul (1 : ℝ), AddCircle.coe_zero]
    exact ha
  obtain ⟨z, hz⟩ := circle_coe_mem_arc_iff.mp hArc
  refine ⟨(Q : ℤ) * z, dvd_mul_right _ _, ?_⟩
  have heq : (cyclicScale h j : ℝ) * θ * (a : ℝ) - (((Q : ℤ) * z : ℤ) : ℝ) =
      ((a : ℝ) * θ - (z : ℝ)) * (Q : ℝ) := by
    push_cast
    change (Q : ℝ) * θ * (a : ℝ) - (Q : ℝ) * z = _
    ring
  rw [heq, abs_mul, abs_of_pos hQ]
  rw [sub_zero] at hz
  calc
    _ < (1 / (128 * (Q : ℝ)) / 2) * (Q : ℝ) := mul_lt_mul_of_pos_right hz hQ
    _ = _ := by field_simp; norm_num

/-- The dispersion branch follows from the circle hitting estimate. -/
theorem dispersion_dissociated_of_hitting (H : CircleHittingEstimate)
    (P : Finset ℕ) (hP : P.Nonempty) (hpos : ∀ a ∈ P, 0 < a)
    (hdisp : ∀ u ∈ P, 64 * (P.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ P.card) :
    ∃ B ⊆ P, Nat.log 2 P.card + 1 ≤ B.card ∧ SignedDissociated (fun b : B => (b.val : ℝ)) := by
  classical
  by_cases hsmall : Nat.log 2 P.card + 1 ≤ 64
  · obtain ⟨y, hy, hsep⟩ := exists_dispersion_singletons P hP hdisp
    have hD := signedDissociated_of_doubling (fun r => (y r : ℝ))
      (fun r => by exact_mod_cast hpos (y r) (hy r)) (fun i j hij => by
        have h' : i < j := by omega
        exact_mod_cast hsep i j h')
    obtain ⟨B, hBP, hBcard, hB⟩ := exists_natural_sd_subset y hy hD
    refine ⟨B, hBP, ?_, hB⟩
    simpa [hBcard] using hsmall
  · let h := Nat.log 2 P.card + 1 - 64
    let s := P.card / 4096
    have hhp : 0 < h := by omega
    have hn : 2 ^ (h + 63) ≤ P.card := by
      have heq : h + 63 = Nat.log 2 P.card := by omega
      rw [heq]
      exact Nat.pow_log_le_self _ hP.card_ne_zero
    have hs : 2 ^ (h + 51) ≤ s := by
      unfold s
      apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
      rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add,
        show h + 51 + 12 = h + 63 by omega]
      exact hn
    have hsp : 0 < s := (by positivity : 0 < 2 ^ (h + 51)).trans_le hs
    have hcard : 64 * s + 63 * (P.card / 64) ≤ P.card := by
      have h64 : 64 * s ≤ P.card / 64 := by
        apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
        have heq : (64 * s) * 64 = 4096 * s := by omega
        rw [heq]
        exact Nat.mul_div_le _ _
      have hx : 64 * (P.card / 64) ≤ P.card := Nat.mul_div_le _ _
      omega
    obtain ⟨L, hL, hsep⟩ := exists_dispersion_blocks P hdisp hsp hcard
    obtain ⟨θ, hlo, hte⟩ := exists_dispersion_frequencies H hP hpos hhp hn L
      (fun r => (hL r).1) (fun r => (hL r).2.symm ▸ hs)
    have ha (i : Fin h) : ∃ a ∈ P, ∀ j, a • (dispersionLowMultiplier h i j • θ j) ∈
        arc (dispersionLowCenter i.val j) (dispersionLowLength h i j) := by
      have hnot := hlo i
      change ¬ (∀ a ∈ P, ¬ ∀ j, a • (dispersionLowMultiplier h i j • θ j) ∈
        arc (dispersionLowCenter i.val j) (dispersionLowLength h i j)) at hnot
      push Not at hnot
      exact hnot
    have hy (r : Fin 64) : ∃ y ∈ L r, ∀ j, y • θ j ∈ arc 0 (dispersionTerminalLength h j) := by
      have hnot := hte r
      change ¬ (∀ y ∈ L r, ¬ ∀ j, y • θ j ∈ arc 0 (dispersionTerminalLength h j)) at hnot
      push Not at hnot
      exact hnot
    choose a haP haHit using ha
    choose y hyL hyHit using hy
    have hθ (j : Fin 3) : ∃ t : ℝ, (t : UnitAddCircle) = θ j :=
      QuotientAddGroup.mk_surjective (θ j)
    choose t ht using hθ
    have hLow (i : Fin h) (j : Fin 3) := dispersion_low_witness i j
      (a := a i) (θ := t j) (by rw [ht j]; exact haHit i j)
    have hTail (r : Fin 64) (j : Fin 3) := dispersion_terminal_witness (h := h) j
      (a := y r) (θ := t j) (by rw [ht j]; exact hyHit r j)
    have hyP (r : Fin 64) : y r ∈ P := (hL r).1 (hyL r)
    have hgap : ∀ i j : Fin 64, i.val + 1 = j.val → 2 * (y i : ℝ) < (y j : ℝ) := by
      intro i j hij
      have hg : i < j := by omega
      exact_mod_cast hsep i j hg _ (hyL i) _ (hyL j)
    have hD := cyclicElimination (fun i => (a i : ℝ)) (fun r => (y r : ℝ)) t
      (Or.inl rfl) hLow hTail (fun r => by exact_mod_cast hpos (y r) (hyP r)) hgap
    let z : Fin h ⊕ Fin 64 → ℕ := Sum.elim a y
    obtain ⟨B, hBP, hBcard, hB⟩ := exists_natural_sd_subset z
      (by rintro (i | r); exacts [haP i, hyP r])
      (by
        have heq : (fun i => (z i : ℝ)) = Sum.elim (fun i => (a i : ℝ)) (fun r => (y r : ℝ)) := by
          funext i
          cases i <;> rfl
        rw [heq]
        exact hD)
    refine ⟨B, hBP, ?_, hB⟩
    rw [hBcard]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega

/-- The all-scale dispersion branch of the logarithmic lower bound. -/
theorem dispersion_dissociated (P : Finset ℕ) (hP : P.Nonempty)
    (hpos : ∀ a ∈ P, 0 < a)
    (hdisp : ∀ u ∈ P, 64 * (P.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ P.card) :
    ∃ B ⊆ P, Nat.log 2 P.card + 1 ≤ B.card ∧ SignedDissociated (fun b : B => (b.val : ℝ)) := by
  exact dispersion_dissociated_of_hitting circle_hitting_probability P hP hpos hdisp

end Erdos963
