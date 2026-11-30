import Erdos963.Basic
import Erdos.Problem963.ResidueTree

open scoped BigOperators

namespace Erdos963.SingleBlock

open Erdos.Problem963

/-- The mass of a leaf at binary branching depth n. -/
noncomputable def halfPow (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem halfPow_pos (n : ℕ) : 0 < halfPow n := by unfold halfPow; positivity

theorem halfPow_mono {a b : ℕ} (h : a ≤ b) : halfPow b ≤ halfPow a := by
  unfold halfPow
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem halfPow_succ (n : ℕ) : halfPow (n + 1) = halfPow n / 2 := by
  unfold halfPow
  rw [pow_succ]
  ring

theorem halfPow_mul_two_pow (n : ℕ) : halfPow n * (2 : ℝ)^n = 1 := by
  unfold halfPow
  rw [← mul_pow]
  norm_num

set_option backward.isDefEq.respectTransparency false in
private theorem sum_word_children {n : ℕ} (S : Finset (Word (n + 1)))
    (f : Word (n + 1) → ℝ) :
    (∑ w ∈ S, f w) = (∑ a ∈ child S false, f (false, a)) +
      ∑ a ∈ child S true, f (true, a) := by
  classical
  have hsum (b : Bool) :
      (∑ a ∈ child S b, f (b, a)) = ∑ w ∈ S.filter (fun a => a.1 = b), f w := by
    unfold child
    rw [Finset.sum_image (f := fun a => f (b, a))]
    · apply Finset.sum_congr rfl
      intro w hw
      have hb : w.1 = b := (Finset.mem_filter.mp hw).2
      have hh : (b, w.2) = w := Prod.ext hb.symm rfl
      simp only [hh]
    · intro x hx y hy hxy
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  rw [hsum, hsum]
  simpa only [Bool.not_eq_false] using
    (Finset.sum_filter_add_sum_filter_not S (fun a => a.1 = false) f).symm

private theorem kraft_word (n : ℕ) (S : Finset (Word n)) :
    (∑ a ∈ S, halfPow (branchRank n S a)) ≤ 1 := by
  induction n with
  | zero =>
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr (by
        intro a _ b _
        cases a
        cases b
        rfl)
      simpa [branchRank, halfPow] using (show (S.card : ℝ) ≤ 1 by exact_mod_cast hcard)
  | succ n ih =>
      classical
      rw [sum_word_children S]
      simp only [branchRank, Bool.not_false, Bool.not_true]
      have h0 := ih (child S false)
      have h1 := ih (child S true)
      by_cases he0 : (child S false).Nonempty
      · by_cases he1 : (child S true).Nonempty
        · simp only [ite_eq_left he0, ite_eq_left he1, halfPow_succ, ← Finset.sum_div]
          linarith
        · have hs1 : child S true = ∅ := Finset.not_nonempty_iff_eq_empty.mp he1
          simpa only [ite_eq_left he0, ite_eq_right he1, add_zero, hs1, Finset.sum_empty, Finset.not_nonempty_empty, ite_false] using h0
      · by_cases he1 : (child S true).Nonempty
        · have hs0 : child S false = ∅ := Finset.not_nonempty_iff_eq_empty.mp he0
          simpa only [ite_eq_left he1, ite_eq_right he0, add_zero, hs0, Finset.sum_empty, Finset.not_nonempty_empty, ite_false, zero_add]
            using h1
        · rw [Finset.not_nonempty_iff_eq_empty.mp he0, Finset.not_nonempty_iff_eq_empty.mp he1]
          simp

/-- The occurring valuations relative to an anchor, excluding the anchor. -/
def valuationLevels (S : Finset ℤ) (a : ℤ) : Finset ℕ :=
  (S.erase a).image (fun b => padicValInt 2 (a - b))

/-- Kraft's inequality for the valuations of differences in a finite integer set. -/
theorem kraft_integer (S : Finset ℤ) :
    (∑ a ∈ S, halfPow (valuationLevels S a).card) ≤ 1 := by
  classical
  by_cases hS : S.Nonempty
  · let v := S.min' hS
    let p : ℤ → ℕ := fun a => (a - v).toNat
    have hp (a : ℤ) (ha : a ∈ S) : (p a : ℤ) = a - v :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (S.min'_le a ha))
    let A := S.image p
    let n := A.sup id
    have hn (a : ℤ) (ha : a ∈ S) : p a < 2 ^ n := by
      have hh : p a ≤ n := Finset.le_sup (f := id) (Finset.mem_image_of_mem p ha)
      exact hh.trans_lt Nat.lt_two_pow_self
    let e := fun a : ℤ => encodeNat n (p a)
    have he : Set.InjOn e S := by
      intro a ha b hb hw
      have hpeq := encodeNat_injective_of_lt n (p a) (p b) (hn a ha) (hn b hb) hw
      have hh := congrArg (fun k : ℕ => (k : ℤ)) hpeq
      rw [hp a ha, hp b hb] at hh
      omega
    let E := S.image e
    have hrank (a : ℤ) (ha : a ∈ S) :
        branchRank n E (e a) ≤ (valuationLevels S a).card := by
      refine (rank_le_levels_card n E (e a)).trans ?_
      have hsub : levels E (e a) ⊆ (valuationLevels S a).image some := by
        intro j hj
        obtain ⟨hj0, b', hb', hdiff⟩ := mem_levels_iff.mp hj
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
        have hab : a ≠ b := by
          intro hab
          subst b
          exact hj0 (hdiff.symm.trans ((firstDiff_eq_none_iff_eq n (e a) (e a)).mpr rfl))
        have hpn : p a ≠ p b := by
          intro h
          exact hab (he ha hb (congrArg (encodeNat n) h))
        have hc : (p a : ℤ) - p b = a - b := by rw [hp a ha, hp b hb]; ring
        have hf := firstDiff_encodeNat_eq_padicValInt n (p a) (p b) (hn a ha) (hn b hb) hpn
        change firstDiff n (e a) (e b) = some (padicValInt 2 ((p a : ℤ) - p b)) at hf
        rw [hc] at hf
        rw [← hdiff, hf]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hab.symm, hb⟩))
      simpa only [Finset.card_image_of_injective _ (Option.some_injective ℕ)] using
        Finset.card_le_card hsub
    calc
      _ ≤ ∑ a ∈ S, halfPow (branchRank n E (e a)) :=
        Finset.sum_le_sum fun a ha => halfPow_mono (hrank a ha)
      _ = ∑ w ∈ E, halfPow (branchRank n E w) := (Finset.sum_image (f := fun w => halfPow (branchRank n E w)) he).symm
      _ ≤ 1 := kraft_word n E
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Select up to r distinct labels by minimum cost. Every cost threshold
contains as many selected labels as the cardinality limit allows. -/
theorem exists_cheapest {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (f : α → β) (cost : α → ℝ) (r : ℕ) :
    ∃ S ⊆ U, S.card = min r (U.image f).card ∧ Set.InjOn f S ∧
      ∀ d : ℝ, (S.filter (fun x => cost x ≤ d)).card =
        min r ((U.filter (fun x => cost x ≤ d)).image f).card := by
  classical
  let R := min r (U.image f).card
  let F := U.powerset.filter (fun S : Finset α => S.card = R ∧ Set.InjOn f (S : Set α))
  have hF : F.Nonempty := by
    obtain ⟨I, hI, hIcard⟩ := Finset.exists_subset_card_eq
      (show R ≤ (U.image f).card by exact min_le_right _ _)
    have hpre : ∀ b ∈ I, ∃ a ∈ U, f a = b := fun b hb => Finset.mem_image.mp (hI hb)
    obtain ⟨T, hTU, hTcard, hTinj, _⟩ := choose_distinct_preimages U I f hpre
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU,
      hTcard.trans hIcard, hTinj⟩⟩
  obtain ⟨S, hSF, hmin⟩ := F.exists_min_image (fun S => ∑ x ∈ S, cost x) hF
  have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hSF).1
  obtain ⟨hScard, hSinj⟩ := (Finset.mem_filter.mp hSF).2
  refine ⟨S, hSU, hScard, hSinj, ?_⟩
  intro d
  let US := U.filter (fun x => cost x ≤ d)
  let SS := S.filter (fun x => cost x ≤ d)
  let I := US.image f
  let J := SS.image f
  have hSS : SS ⊆ S := Finset.filter_subset _ _
  have hSSU : SS ⊆ US := Finset.filter_subset_filter _ hSU
  have hJcard : J.card = SS.card := Finset.card_image_of_injOn (hSinj.mono hSS)
  have hJI : J ⊆ I := Finset.image_subset_image hSSU
  change SS.card = min r I.card
  have hb : SS.card ≤ min r I.card := le_min
    ((Finset.card_le_card hSS).trans (hScard ▸ min_le_left _ _))
    (hJcard ▸ Finset.card_le_card hJI)
  refine hb.antisymm ?_
  by_contra h
  have hcard : SS.card < min r I.card := lt_of_not_ge h
  have hI : I.card ≤ (U.image f).card :=
    Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hSSlt : SS.card < S.card := by
    rw [hScard]
    exact hcard.trans_le (min_le_min_left _ hI)
  obtain ⟨b, hbI, hbJ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show J.card < I.card by rw [hJcard]; exact hcard.trans_le (min_le_right _ _))
  obtain ⟨y, hyUS, hyf⟩ := Finset.mem_image.mp hbI
  have hyd : cost y ≤ d := (Finset.mem_filter.mp hyUS).2
  have hyS : y ∉ S := by
    intro hy
    exact hbJ (hyf ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hyd⟩))
  have hz : ∃ z ∈ S, d < cost z ∧ ∀ x ∈ S.erase z, f x ≠ f y := by
    by_cases hy : f y ∈ S.image f
    · obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
      have hzgt : d < cost z := by
        by_contra! hh
        exact hbJ (hyf ▸ hzy ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz, hh⟩))
      refine ⟨z, hz, hzgt, fun x hx heq => ?_⟩
      exact (Finset.mem_erase.mp hx).1
        (hSinj (Finset.mem_of_mem_erase hx) hz (heq.trans hzy.symm))
    · obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hSSlt
      refine ⟨z, hz, lt_of_not_ge (fun hh => hz' (Finset.mem_filter.mpr ⟨hz, hh⟩)), ?_⟩
      intro x hx hxy
      exact hy (hxy ▸ Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hx))
  obtain ⟨z, hzS, hzd, hfresh⟩ := hz
  let T := insert y (S.erase z)
  have hyE : y ∉ S.erase z := fun hy => hyS (Finset.mem_of_mem_erase hy)
  have hTU : T ⊆ U :=
    Finset.insert_subset (Finset.mem_filter.mp hyUS).1 ((Finset.erase_subset _ _).trans hSU)
  have hTcard : T.card = R := by
    rw [Finset.card_insert_of_notMem hyE, Finset.card_erase_of_mem hzS, ← hScard]
    have hh : 0 < S.card := Finset.card_pos.mpr ⟨z, hzS⟩
    omega
  have hTinj : Set.InjOn f T := by
    intro x hx x' hx' heq
    change x ∈ insert y (S.erase z) at hx
    change x' ∈ insert y (S.erase z) at hx'
    rcases Finset.mem_insert.mp hx with hxy | hx
    · rcases Finset.mem_insert.mp hx' with hx'y | hx'
      · exact hxy.trans hx'y.symm
      · exact (hfresh x' hx' (heq.symm.trans (congrArg f hxy))).elim
    · rcases Finset.mem_insert.mp hx' with hx'y | hx'
      · exact (hfresh x hx (heq.trans (congrArg f hx'y))).elim
      · exact hSinj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hx') heq
  have ht := hmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hTcard, hTinj⟩)
  change (∑ x ∈ S, cost x) ≤ ∑ x ∈ insert y (S.erase z), cost x at ht
  rw [Finset.sum_insert hyE, ← Finset.add_sum_erase _ cost hzS] at ht
  linarith

end Erdos963.SingleBlock
