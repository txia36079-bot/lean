import Erdos963.DyadicAssembly
import Erdos963.BlockChoice
import Erdos.Problem963.IntegerModel

open scoped BigOperators

namespace Erdos963

theorem signedDissociated_of_injective_image {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : Function.Injective a)
    (hd : AddDissociated (↑(Finset.univ.image a) : Set ℝ)) : SignedDissociated a := by
  classical
  intro e he hz
  let P := Finset.univ.filter fun i => e i = 1
  let N := Finset.univ.filter fun i => e i = -1
  have hcoeff (i : ι) : (e i : ℝ) = (if e i = 1 then 1 else 0) - (if e i = -1 then 1 else 0) := by
    have hi := abs_le.mp (he i)
    obtain h | h | h : e i = -1 ∨ e i = 0 ∨ e i = 1 := by omega
    all_goals simp [h]
  have hPN : P.sum a = N.sum a := by
    have hh : (∑ i, (e i : ℝ) * a i) = P.sum a - N.sum a := by
      simp_rw [hcoeff, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
      simp only [P, N, Finset.sum_filter]
    linarith
  have h := hd
    (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.subset_univ P)))
    (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.subset_univ N)))
    (by simpa only [Finset.sum_image (fun _ _ _ _ h => ha h)] using hPN)
  have heq : P = N := (Finset.image_inj ha).mp h
  funext i
  have hi := abs_le.mp (he i)
  have hh := Finset.ext_iff.mp heq i
  simp [P, N] at hh
  change e i = 0
  omega

private theorem signedDissociated_sum_of_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {y : κ → ℝ} (idx : κ → ℕ) (hi : Function.Injective idx)
    (ha : SignedDissociated a) (hy : ∀ j, 0 < y j)
    (hbudget : ∀ j, (∑ i, |a i|) +
      (∑ k ∈ Finset.univ.filter (fun k => idx k < idx j), |y k|) < y j) :
    SignedDissociated (Sum.elim a y) := by
  classical
  intro e he hz
  let ε : ι → ℤ := e ∘ Sum.inl
  let γ : κ → ℤ := e ∘ Sum.inr
  have hε : Ternary ε := fun i => he (Sum.inl i)
  have hγ : Ternary γ := fun j => he (Sum.inr j)
  have hrel : (∑ i, (ε i : ℝ) * a i) + (∑ j, (γ j : ℝ) * y j) = 0 := by
    simpa [Fintype.sum_sum_type, ε, γ] using hz
  have hγ0 : γ = 0 := by
    by_contra hγne
    let U := Finset.univ.filter fun j => γ j ≠ 0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hγne
    have hU : U.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image U idx hU
    have htne : γ t ≠ 0 := (Finset.mem_filter.mp ht).2
    have hγabs : |(γ t : ℝ)| = 1 := by
      have hl := abs_le.mp (hγ t)
      obtain h | h : γ t = -1 ∨ γ t = 1 := by omega
      all_goals simp [h]
    have hsum :
        (∑ j, (γ j : ℝ) * y j) =
          (γ t : ℝ) * y t + ∑ j ∈ U.erase t, (γ j : ℝ) * y j := by
      rw [Finset.add_sum_erase U (fun j => (γ j : ℝ) * y j) ht, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : γ j = 0 <;> simp [h]
    have hsmall :
        |∑ j ∈ U.erase t, (γ j : ℝ) * y j| ≤
          ∑ j ∈ Finset.univ.filter (fun j => idx j < idx t), |y j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun j => |y j|) (fun j _ => ?_)).trans ?_
      · have hb : |(γ j : ℝ)| ≤ 1 := by exact_mod_cast hγ j
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg (y j))
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne (hmax j hj) (fun hh => hne (hi hh))⟩
        · exact fun _ _ _ => abs_nonneg _
    have hh :
        (γ t : ℝ) * y t =
          -((∑ i, (ε i : ℝ) * a i) + ∑ j ∈ U.erase t, (γ j : ℝ) * y j) := by
      rw [hsum] at hrel
      linarith
    have hT := (abs_add_le _ _).trans (add_le_add (abs_weighted_sum_le hε a) hsmall)
    rw [← abs_neg, ← hh, abs_mul, hγabs, abs_of_pos (hy _), one_mul] at hT
    exact (not_lt_of_ge hT) (hbudget t)
  have hε0 := ha ε hε (by simpa [hγ0] using hrel)
  funext j
  cases j with
  | inl i => exact congrFun hε0 i
  | inr j => exact congrFun hγ0 j

private theorem sum_dyadic_range (d : ℕ) :
    (∑ i ∈ Finset.range d, (2 : ℝ) ^ (i + 1)) = 2 ^ (d + 1) - 2 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℝ) (d + 1)]
    ring

/-- The extraction from well-spaced dyadic blocks, allowing an initial
dissociated family whose sum fits below half of each appended scale. -/
theorem signedDissociated_of_spaced_dyadic_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {y : κ → ℝ} (idx : κ → ℕ) (hi : Function.Injective idx)
    (ha : SignedDissociated a)
    (hy : ∀ j, (2 : ℝ) ^ idx j ≤ y j ∧ y j ≤ (2 : ℝ) ^ (idx j + 1))
    (hgap : ∀ j k, idx j < idx k → idx j + 3 ≤ idx k)
    (hbase : ∀ j, (∑ i, |a i|) < (2 : ℝ) ^ idx j / 2) :
    SignedDissociated (Sum.elim a y) := by
  classical
  have hypos (j : κ) : 0 < y j := (by positivity : 0 < (2 : ℝ) ^ idx j).trans_le (hy j).1
  refine signedDissociated_sum_of_budget idx hi ha hypos ?_
  intro j
  let F := Finset.univ.filter fun k => idx k < idx j
  by_cases hj : F.Nonempty
  · obtain ⟨k, hk⟩ := hj
    have hkj := hgap k j (Finset.mem_filter.mp hk).2
    let d := idx j - 2
    have hd : (F.image idx) ⊆ Finset.range d := by
      intro b hb
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hb
      have hh := hgap i j (Finset.mem_filter.mp hi').2
      exact Finset.mem_range.mpr (by dsimp [d]; omega)
    have hsum : (∑ k ∈ F, |y k|) ≤ (2 : ℝ) ^ idx j / 2 := calc
      _ ≤ ∑ k ∈ F, (2 : ℝ) ^ (idx k + 1) := Finset.sum_le_sum fun k _ => by
        simpa [abs_of_pos (hypos k)] using (hy k).2
      _ = ∑ b ∈ F.image idx, (2 : ℝ) ^ (b + 1) :=
        (Finset.sum_image (f := fun b : ℕ => (2 : ℝ) ^ (b + 1))
          (fun i _ k _ h => hi h)).symm
      _ ≤ ∑ b ∈ Finset.range d, (2 : ℝ) ^ (b + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)
      _ ≤ (2 : ℝ) ^ idx j / 2 := by
        rw [sum_dyadic_range]
        have heq : idx j = (d + 1) + 1 := by dsimp [d]; omega
        conv_rhs => rw [heq, pow_succ]
        linarith
    have h := add_lt_add_of_lt_of_le (hbase j) hsum
    exact (by linarith [(hy j).1] : (∑ i, |a i|) + ∑ k ∈ F, |y k| < y j)
  · have hF : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj
    change (∑ i, |a i|) + ∑ k ∈ F, |y k| < y j
    simp only [hF, Finset.sum_empty, add_zero]
    have hp : 0 < (2 : ℝ) ^ idx j := by positivity
    linarith [hbase j, (hy j).1]


/-- A dissociated integer block can be extended by one representative from every
chosen, well-separated dyadic block lying above its total magnitude. -/
theorem exists_extend_spaced_blocks (A B : Finset ℤ) (J : Finset ℕ)
    (hBA : B ⊆ A) (hB : AddDissociated (B : Set ℤ))
    (hy : ∀ j ∈ J, ∃ y ∈ A, (2 : ℝ) ^ j ≤ (y : ℝ) ∧ (y : ℝ) ≤ (2 : ℝ) ^ (j + 1))
    (hgap : ∀ j ∈ J, ∀ k ∈ J, j < k → j + 3 ≤ k)
    (hbase : ∀ j ∈ J, (∑ b ∈ B, |(b : ℝ)|) < (2 : ℝ) ^ j / 2) :
    ∃ D ⊆ A, AddDissociated (D : Set ℤ) ∧ D.card = B.card + J.card := by
  classical
  have hy' (j : J) : ∃ y ∈ A, (2 : ℝ) ^ j.val ≤ (y : ℝ) ∧
      (y : ℝ) ≤ (2 : ℝ) ^ (j.val + 1) := hy j.val j.property
  choose y hyA hylo hyhi using hy'
  let a : B → ℝ := fun b => b.val
  let z : B ⊕ J → ℤ := Sum.elim Subtype.val y
  let zR : B ⊕ J → ℝ := fun i => z i
  have ha : SignedDissociated a := by
    apply signedDissociated_of_injective_image
    · exact Int.cast_injective.comp Subtype.val_injective
    · apply Erdos.Problem963.addDissociated_image_of_subset_sum_reflection Subtype.val a
        Subtype.val_injective (Int.cast_injective.comp Subtype.val_injective)
      · intro S T
        change (∑ x ∈ S, x.val) = (∑ x ∈ T, x.val) ↔
          (∑ x ∈ S, (x.val : ℝ)) = ∑ x ∈ T, (x.val : ℝ)
        simp only [← Int.cast_sum, Int.cast_inj]
      · simpa using hB
  have hzR : SignedDissociated zR := by
    have heq : zR = Sum.elim a (fun j => (y j : ℝ)) := by
      funext i
      cases i <;> rfl
    rw [heq]
    refine signedDissociated_of_spaced_dyadic_blocks Subtype.val Subtype.val_injective ha
      (fun j => ⟨hylo j, hyhi j⟩) (fun j k => hgap _ j.property _ k.property) ?_
    intro j
    have hsum : (∑ b : B, |a b|) = ∑ b ∈ B, |(b : ℝ)| := by
      exact Finset.sum_attach B (fun b : ℤ => |(b : ℝ)|)
    rw [hsum]
    exact hbase _ j.property
  have hz : Function.Injective z := by
    intro i j h
    exact hzR.injective (congrArg (fun v : ℤ => (v : ℝ)) h)
  refine ⟨Finset.univ.image z, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rcases i with i | j
    · exact hBA i.property
    · exact hyA j
  · apply Erdos.Problem963.addDissociated_image_of_subset_sum_reflection zR z
      hzR.injective hz _ _ hzR.image
    intro S T
    change (∑ x ∈ S, (z x : ℝ)) = (∑ x ∈ T, (z x : ℝ)) ↔
      (∑ x ∈ S, z x) = ∑ x ∈ T, z x
    simp only [← Int.cast_sum, Int.cast_inj]
  · rw [Finset.card_image_of_injective _ hz]
    simp

end Erdos963
