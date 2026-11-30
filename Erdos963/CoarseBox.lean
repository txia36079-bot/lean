import Erdos963.LocalAssembly
import Erdos963.Labels
import Erdos.Problem963.ResidueTree
import Erdos.Problem963.Valuation

open scoped BigOperators

namespace Erdos963

private theorem ternary_sum_eq_zero_of_distinct_valuation {κ : Type*} [Fintype κ]
    (v : κ → ℤ) (hv : ∀ j, v j ≠ 0)
    (hd : Function.Injective (fun j => padicValInt 2 (v j)))
    (γ : κ → ℤ) (hγ : Ternary γ) (hzero : (∑ j, γ j * v j) = 0) : γ = 0 := by
  classical
  by_contra hne
  let T := Finset.univ.filter (fun j => γ j ≠ 0)
  have hT : T.Nonempty := by
    push Not at hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hsign (j : κ) (hj : j ∈ T) : γ j = 1 ∨ γ j = -1 := by
    have hne' := (Finset.mem_filter.mp hj).2
    obtain ⟨hl, hu⟩ := abs_le.mp (hγ j)
    omega
  have hs :
      (∑ j ∈ T, γ j * v j) ≠ 0 :=
    Erdos.Problem963.signed_sum_ne_zero_of_distinct_valuation T v γ hT
      (fun j _ => hv j) hd.injOn hsign
  apply hs
  rw [show (∑ j ∈ T, γ j * v j) = ∑ j, γ j * v j by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : γ j = 0 <;> simp [T, hj]]
  exact hzero

/-- A coarse box has a pivot with logarithmically many independent differences. -/
theorem exists_valuation_companions (D : Finset ℤ) (hD : D.Nonempty) :
    ∃ x ∈ D, ∃ y : Fin (Nat.log 2 D.card) → ℤ, (∀ j, y j ∈ D) ∧
      ∀ γ : Fin (Nat.log 2 D.card) → ℤ, Ternary γ → (∑ j, γ j * (y j - x)) = 0 → γ = 0 := by
  classical
  generalize hh : Nat.log 2 D.card = k
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := hD
    exact ⟨x, hx, Fin.elim0, fun j => Fin.elim0 j, fun _ _ _ => Subsingleton.elim _ _⟩
  | succ k =>
    have hcard := Nat.pow_log_le_self 2 hD.card_ne_zero
    rw [hh, pow_succ] at hcard
    have hd : 2 ^ k < D.card := by
      have : 0 < (2 : ℕ) ^ k := by positivity
      omega
    obtain ⟨x, hx, T, hTD, hTsize, hTnot, hd⟩ :=
      Erdos.Problem963.exists_int_valuation_companions D k hd
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ T.card by omega)
    let E : Fin (k + 1) ≃ U :=
      (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    let y : Fin (k + 1) → ℤ := fun j => (E j).val
    refine ⟨x, hx, y, fun j => hTD (hUT (E j).property), ?_⟩
    apply ternary_sum_eq_zero_of_distinct_valuation
    · intro j hj
      have heq : y j = x := sub_eq_zero.mp hj
      exact hTnot (heq ▸ hUT (E j).property)
    · intro i j hij
      apply E.injective
      apply Subtype.ext
      exact hd (hUT (E i).property) (hUT (E j).property) hij

/-- The distance estimate for two selections in a common fine and coarse box. -/
theorem sum_dist_le_of_boxes {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [PseudoMetricSpace Y] (z : ι → Y) (y : κ → Y) (u : Y) (x : ι)
    {df dc : ℝ} (hz : ∀ i, dist (z i) (z x) ≤ df)
    (hux : dist u (z x) ≤ df) (hy : ∀ j, dist (y j) u ≤ dc) :
    (∑ i : ι ⊕ κ, dist (Sum.elim z y i) (z x)) ≤
      (Fintype.card ι : ℝ) * df + (Fintype.card κ : ℝ) * (dc + df) := by
  rw [Fintype.sum_sum_type]
  change (∑ i, dist (z i) (z x)) + (∑ j, dist (y j) (z x)) ≤ _
  apply add_le_add
  · simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hz i)
  · have h j : dist (y j) (z x) ≤ dc + df :=
      (dist_triangle _ u _).trans (add_le_add (hy j) hux)
    simpa [mul_add] using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

/-- Assemble the marked affine family from a coarse residue class and the
representatives in the fine box at its selected pivot. -/
theorem exists_marked_family_of_coarse_class {g h p : ℕ} [Fact h.Prime]
    (v : Fin g → ℕ) (hv : Erdos1.BalancedModular p v) (hg : 0 < g)
    (D : Finset ℤ) (hD : D.Nonempty)
    (Φ : ℤ → Fin 3 → ℝ)
    {df dc : ℝ}
    (hcount : Nat.log 2 D.card < h)
    (hclose : (g : ℝ) * df + (Nat.log 2 D.card : ℝ) * (dc + df) < 1)
    (hDh : ∀ x ∈ D, ∀ y ∈ D, (y : ZMod h) = (x : ZMod h))
    (hDp : ∀ x ∈ D, ∀ y ∈ D, (y : ZMod p) = (x : ZMod p))
    (hbox : ∀ x ∈ D, ∀ y ∈ D, dist (Φ y) (Φ x) ≤ dc)
    (S : Finset ℤ) (hDS : D ⊆ S)
    (hfine : ∀ x₀ ∈ D, ∃ (z : Fin g → ℤ) (b : ZMod h) (c : ZMod p),
      (∀ i, z i ∈ S) ∧ (∀ i, (z i : ZMod h) = b) ∧ (x₀ : ZMod h) ≠ b ∧
      (∀ i, (z i : ZMod p) = c + (v i : ZMod p)) ∧
      (∀ i j, dist (Φ (z i)) (Φ (z j)) ≤ df) ∧
      (∀ i, dist (Φ x₀) (Φ (z i)) ≤ df)) :
    ∃ (w : Fin (g + Nat.log 2 D.card) → ℤ) (x : Fin (g + Nat.log 2 D.card)),
      (∀ i, w i ∈ S) ∧ AffineDissociated w ∧ (∑ i, dist (Φ (w i)) (Φ (w x))) < 1 := by
  obtain ⟨x₀, hx₀, y, hy, hyInd⟩ := exists_valuation_companions D hD
  obtain ⟨z, b, c, hzS, hzh, hzsep, hzp, hzz, hxz⟩ := hfine x₀ hx₀
  let i₀ : Fin g := ⟨0, hg⟩
  let E : (Fin g ⊕ Fin (Nat.log 2 D.card)) ≃ Fin (g + Nat.log 2 D.card) := finSumFinEquiv
  let w : Fin (g + Nat.log 2 D.card) → ℤ := Sum.elim z y ∘ E.symm
  have hw := affineDissociated_of_two_moduli (by simpa using hcount) hzh
    (fun j => hDh _ hx₀ _ (hy j)) hzsep hzp (fun j => hDp _ hx₀ _ (hy j)) hv hyInd
  refine ⟨w, E (Sum.inl i₀), ?_, hw.comp_equiv E.symm, ?_⟩
  · intro i
    change Sum.elim z y (E.symm i) ∈ S
    cases E.symm i with
    | inl j => exact hzS j
    | inr j => exact hDS (hy j)
  · have hd := sum_dist_le_of_boxes (Φ ∘ z) (Φ ∘ y) (Φ x₀) i₀
      (fun i => hzz i i₀) (hxz i₀) (fun j => hbox _ hx₀ _ (hy j))
    have heq : (∑ i, dist (Φ (w i)) (Φ (w (E (Sum.inl i₀))))) =
        ∑ j : Fin g ⊕ Fin (Nat.log 2 D.card), dist (Φ (Sum.elim z y j)) (Φ (z i₀)) := by
      apply Fintype.sum_equiv E.symm
      intro j
      simp [w]
    rw [heq]
    apply lt_of_le_of_lt _ hclose
    simpa [Function.comp_def, Sum.elim_comp_inl, Sum.elim_comp_inr, Fintype.sum_sum_type] using hd

end Erdos963
