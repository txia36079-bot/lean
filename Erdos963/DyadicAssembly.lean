import Erdos963.Basic

open scoped BigOperators

namespace Erdos963

/-- The extension step used when points are appended from well-separated blocks. -/
theorem SignedDissociated.adjoin {ι : Type*} [Fintype ι] {a : ι → ℝ} {b : ℝ}
    (ha : SignedDissociated a) (hb : (∑ i, |a i|) < b) :
    SignedDissociated (Sum.elim a (fun _ : Unit => b)) := by
  intro e he hzero
  let e' : ι → ℤ := e ∘ Sum.inl
  let c : ℤ := e (Sum.inr ())
  have hbal : (∑ i, (e' i : ℝ) * a i) + (c : ℝ) * b = 0 := by
    rw [Fintype.sum_sum_type] at hzero
    change (∑ i, (e' i : ℝ) * a i) + (∑ u : Unit, (e (Sum.inr u) : ℝ) * b) = 0 at hzero
    simpa [c] using hzero
  have he' : Ternary e' := fun i => he (Sum.inl i)
  have hc : c = 0 := by
    have h := (abs_weighted_sum_le he' a).trans_lt hb
    rw [eq_neg_of_add_eq_zero_left hbal, abs_neg, abs_mul] at h
    have hbpos : 0 < b := lt_of_le_of_lt
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hb
    rw [abs_of_pos hbpos] at h
    exact integer_eq_zero_of_abs_lt_one (by nlinarith)
  have hz : e' = 0 := ha e' he' (by simpa [hc] using hbal)
  funext i
  cases i with
  | inl i => exact congrFun hz i
  | inr u =>
    cases u
    exact hc

theorem SignedDissociated.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : SignedDissociated a) (E : κ ≃ ι) :
    SignedDissociated (a ∘ E) := by
  intro e he hz
  let e' : ι → ℤ := e ∘ E.symm
  have h : (∑ i, (e' i : ℝ) * a i) = ∑ j, (e j : ℝ) * (a ∘ E) j := by
    apply Fintype.sum_equiv E.symm
    intro i
    simp [e']
  have he' := ha e' (fun i => he (E.symm i)) (h.trans hz)
  funext j
  simpa [e'] using congrFun he' (E j)

/-- The earlier block can be followed by any finite increasing sequence whose
terms exceed the sum of the initial block and of all preceding terms. -/
theorem SignedDissociated.adjoin_range {r s : ℕ} {a : Fin r → ℝ} {y : Fin s → ℝ}
    (ha : SignedDissociated a)
    (hy : ∀ j, (∑ i, |a i|) + ∑ i ∈ Finset.univ.filter (· < j), |y i| < y j) :
    SignedDissociated (Sum.elim a y) := by
  induction s with
  | zero =>
    let E : Fin r ⊕ Fin 0 ≃ Fin r := Equiv.sumEmpty _ _
    have heq : Sum.elim a y = a ∘ E := by
      funext i
      cases i with
      | inl i => simp [E]
      | inr j => exact Fin.elim0 j
    rw [heq]
    exact ha.comp_equiv E
  | succ s ih =>
    let y₀ : Fin s → ℝ := y ∘ Fin.castSucc
    have hsum (j : Fin s) :
        (∑ i ∈ Finset.univ.filter (· < j), |y₀ i|) =
          ∑ i ∈ Finset.univ.filter (· < j.castSucc), |y i| := by
      simp only [Finset.sum_filter]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ Fin.last s < j.castSucc := by
        change ¬ s < j.val
        omega
      simp only [hlast, ite_false, add_zero, Fin.castSucc_lt_castSucc_iff, y₀, Function.comp_apply]
    have hprev : SignedDissociated (Sum.elim a y₀) := by
      apply ih
      intro j
      rw [hsum j]
      exact hy j.castSucc
    let E : Fin r ⊕ Fin (s + 1) ≃ (Fin r ⊕ Fin s) ⊕ Unit :=
      (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique (Fin 1) Unit)))).trans
          (Equiv.sumAssoc _ _ _).symm
    have hprevsum : (∑ i : Fin r ⊕ Fin s, |Sum.elim a y₀ i|) =
        (∑ i, |a i|) + ∑ i ∈ Finset.univ.filter (· < Fin.last s), |y i| := by
      rw [Fintype.sum_sum_type, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp [y₀, Fin.lt_def]
    have hstep := hprev.adjoin (b := y (Fin.last s)) (hprevsum.trans_lt (hy _))
    have heq : Sum.elim a y = Sum.elim (Sum.elim a y₀) (fun _ : Unit => y (Fin.last s)) ∘ E := by
      funext i
      cases i with
      | inl i => rfl
      | inr j =>
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [E, Function.comp_def, Equiv.sumAssoc]
        · simp [E, Function.comp_def, Equiv.sumAssoc, y₀]
    rw [heq]
    exact hstep.comp_equiv E

end Erdos963
