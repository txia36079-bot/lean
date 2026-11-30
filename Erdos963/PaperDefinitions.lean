import Erdos963.Dimension
import Erdos963.DyadicBlocks

open scoped BigOperators

namespace Erdos963

/-- The largest number of elements in a dissociated subset of a finite set. -/
noncomputable def r {G : Type*} [AddCommGroup G] (A : Finset G) : ℕ := by
  classical
  exact (A.powerset.filter (fun B : Finset G => AddDissociated (↑B : Set G))).sup Finset.card

theorem card_le_r {G : Type*} [AddCommGroup G] {A B : Finset G}
    (hB : B ⊆ A) (hd : AddDissociated (B : Set G)) : B.card ≤ r A := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hd⟩)

theorem r_le {G : Type*} [AddCommGroup G] (A : Finset G) {k : ℕ}
    (h : ∀ B ⊆ A, AddDissociated (B : Set G) → B.card ≤ k) : r A ≤ k := by
  classical
  unfold r
  apply Finset.sup_le
  intro B hB
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hB
  exact h B (Finset.mem_powerset.mp hs) hd

theorem r_mono {G : Type*} [AddCommGroup G] {A B : Finset G} (h : A ⊆ B) :
    r A ≤ r B :=
  r_le A fun _ hD hd => card_le_r (hD.trans h) hd

theorem exists_dissociated_card_r {G : Type*} [AddCommGroup G] (A : Finset G) :
    ∃ B ⊆ A, AddDissociated (B : Set G) ∧ B.card = r A := by
  classical
  let T := A.powerset.filter (fun B : Finset G => AddDissociated (↑B : Set G))
  have hT : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨B, hB, he⟩ := Finset.exists_mem_eq_sup T hT Finset.card
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hB
  exact ⟨B, Finset.mem_powerset.mp hs, hd, he.symm⟩

theorem f_le_r (A : Finset ℝ) : f A.card ≤ r A := by
  obtain ⟨B, hBA, hk, hd⟩ := exists_dissociated_card_f A
  exact hk.trans (card_le_r hBA hd)

theorem exists_rank_minimizer (n : ℕ) : ∃ A : Finset ℝ, A.card = n ∧ r A = f n := by
  by_contra! hn
  have h : f n + 1 ≤ f n := le_f_of_guaranteed fun A hA => by
    obtain ⟨B, hBA, hd, hc⟩ := exists_dissociated_card_r A
    have hlow := f_le_r A
    rw [hA] at hlow
    have hne := hn A hA
    exact ⟨B, hBA, by omega, hd⟩
  omega

/-- The manuscript's minimum-of-maxima definition of `f`. -/
theorem f_eq_sInf_rank (n : ℕ) :
    f n = sInf {d : ℕ | ∃ A : Finset ℝ, A.card = n ∧ r A = d} := by
  obtain ⟨A, hA, hr⟩ := exists_rank_minimizer n
  have hf : f n ∈ {d : ℕ | ∃ A : Finset ℝ, A.card = n ∧ r A = d} := ⟨A, hA, hr⟩
  apply le_antisymm
  · apply le_csInf ⟨f n, hf⟩
    rintro d ⟨B, hB, rfl⟩
    simpa [hB] using f_le_r B
  · exact csInf_le (OrderBot.bddBelow _) hf

/-- The ternary-relation characterization of dissociation in Definition 1.1. -/
theorem addDissociated_iff_signedDissociated (A : Finset ℝ) :
    AddDissociated (A : Set ℝ) ↔ SignedDissociated (fun a : A => (a : ℝ)) := by
  classical
  have hA : Finset.univ.image (fun a : A => (a : ℝ)) = A := by ext a; simp
  constructor
  · intro h
    apply signedDissociated_of_injective_image Subtype.val_injective
    simpa only [hA] using h
  · intro h
    simpa only [hA] using h.image

/-- For affine dissociation, only subsets of equal cardinality are compared. -/
def AffineDissociatedReal (A : Finset ℝ) : Prop :=
  ∀ B C : Finset A, B.card = C.card →
    (∑ a ∈ B, (a : ℝ)) = (∑ a ∈ C, (a : ℝ)) → B = C

/-- The balanced ternary-relation characterization of affine dissociation. -/
private theorem sum_ite_mem_univ {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid G] (S : Finset ι) (a : ι → G) :
    (∑ i, if i ∈ S then a i else 0) = ∑ i ∈ S, a i := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem affineDissociatedReal_iff_balanced (A : Finset ℝ) :
    AffineDissociatedReal A ↔
      ∀ e : A → ℤ, Ternary e → (∑ i, e i) = 0 →
        (∑ i, (e i : ℝ) * (i : ℝ)) = 0 → e = 0 := by
  classical
  constructor
  · intro h e he hb hz
    let P := Finset.univ.filter (fun i => e i = 1)
    let N := Finset.univ.filter (fun i => e i = -1)
    have hsplit (i : A) : e i = (if e i = 1 then 1 else 0) - (if e i = -1 then 1 else 0) := by
      obtain ⟨hl, hu⟩ := abs_le.mp (he i)
      obtain h' | h' | h' : e i = -1 ∨ e i = 0 ∨ e i = 1 := by omega
      all_goals simp [h']
    have hb' := Finset.sum_congr (s₁ := (Finset.univ : Finset A)) rfl (fun i _ => hsplit i)
    have hbal : (P.card : ℤ) - (N.card : ℤ) = 0 := by
      rw [hb', Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hb
      simpa [P, N] using hb
    have hcard : P.card = N.card := by omega
    have hcoef (i : A) : (e i : ℝ) = (if e i = 1 then 1 else 0) - (if e i = -1 then 1 else 0) := by
      exact_mod_cast hsplit i
    have hrewrite := Finset.sum_congr (s₁ := (Finset.univ : Finset A)) rfl
      (fun i _ => congrArg (fun x : ℝ => x * (i : ℝ)) (hcoef i))
    have hsum : (∑ i ∈ P, (i : ℝ)) - (∑ i ∈ N, (i : ℝ)) = 0 := by
      rw [hrewrite] at hz
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        ← Finset.sum_filter] at hz
      exact hz
    have hPN := h P N hcard (sub_eq_zero.mp hsum)
    funext i
    have hi := Finset.ext_iff.mp hPN i
    simp [P, N] at hi
    obtain ⟨hl, hu⟩ := abs_le.mp (he i)
    change e i = 0
    omega
  · intro h B C hcard hsum
    let e : A → ℤ := fun i => (if i ∈ B then 1 else 0) - (if i ∈ C then 1 else 0)
    have he : Ternary e := by
      intro i
      dsimp [e]
      split_ifs <;> norm_num
    have hb : (∑ i, e i) = 0 := by
      simp only [e, Finset.sum_sub_distrib, sum_ite_mem_univ, Finset.sum_const,
        hcard, sub_self]
    have hr : (∑ i, (e i : ℝ) * (i : ℝ)) = 0 := by
      simpa only [e, Int.cast_sub, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
        sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, sum_ite_mem_univ]
        using (sub_eq_zero.mpr hsum)
    have he0 := h e he hb hr
    ext i
    have hi : e i = 0 := congrFun he0 i
    by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> simp [e, hB, hC] at hi ⊢

end Erdos963
