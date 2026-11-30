import Erdos963.SingleBlockEstimates
import Erdos963.Boxes
import Erdos.Problem963.Valuation
import Erdos.Problem963.IntegerModel

open scoped BigOperators

namespace Erdos963

open SingleBlock

private theorem ternary_valuation_free {ι : Type*} [Fintype ι]
    (d : ι → ℤ) (hn : ∀ i, d i ≠ 0)
    (hi : Function.Injective (fun i => padicValInt 2 (d i))) {e : ι → ℤ}
    (he : Ternary e) (hzero : (∑ i, e i * d i) = 0) : e = 0 := by
  classical
  by_contra h
  let B := Finset.univ.filter (fun i => e i ≠ 0)
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp h
  have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩⟩
  have hs (j : ι) (hj : j ∈ B) : e j = 1 ∨ e j = -1 := by
    have hne := (Finset.mem_filter.mp hj).2
    have hb := abs_le.mp (he j)
    omega
  have hneq := Erdos.Problem963.signed_sum_ne_zero_of_distinct_valuation
    B d e hB (fun j _ => hn j) hi.injOn hs
  apply hneq
  refine (?_ : (∑ j ∈ B, e j * d j) = ∑ j, e j * d j).trans hzero
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : e j = 0 <;> simp [hj]

private theorem short_pivot_dissociated (a : ℤ) (B : Finset ℤ)
    (haB : a ∉ B) (ha : 0 < (a : ℝ))
    (hval : Set.InjOn (fun x => padicValInt 2 (a - x)) (B : Set ℤ))
    (hcost : (∑ b ∈ B, |(b : ℝ) - a|) < (a : ℝ)) :
    AddDissociated (↑(insert a B) : Set ℤ) := by
  classical
  let x : Unit ⊕ B → ℤ := Sum.elim (fun _ => a) Subtype.val
  let f : Unit ⊕ B → ℝ := fun i => x i
  let delta : B → ℤ := fun b => a - b.val
  have hsum : (∑ b : B, |(delta b : ℝ)|) < (a : ℝ) := by
    have h := Finset.sum_attach B (fun b : ℤ => |(b : ℝ) - a|)
    simpa only [delta, Int.cast_sub, abs_sub_comm (a : ℝ)] using
      h ▸ hcost
  have hf : SignedDissociated f := by
    intro e he hrel
    let c : ℤ := ∑ i, e i
    let eb : B → ℤ := fun b => e (Sum.inr b)
    have heb : Ternary eb := fun b => he (Sum.inr b)
    have hrel' : (∑ b : B, (eb b : ℝ) * (delta b : ℝ)) = (c : ℝ) * (a : ℝ) := by
      have h : (∑ i, (e i : ℝ) * ((a : ℝ) - f i)) = (c : ℝ) * (a : ℝ) := by
        rw [Int.cast_sum, Finset.sum_mul]
        simp_rw [mul_sub, Finset.sum_sub_distrib, hrel, sub_zero]
      simpa [Fintype.sum_sum_type, eb, delta, f, x] using h
    have hc : c = 0 := by
      by_contra hne
      have hcpos : 0 < |c| := abs_pos.mpr hne
      have hcone : (1 : ℤ) ≤ |c| := by omega
      have hconeR : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hcone
      have hbound := abs_weighted_sum_le heb (fun b : B => (delta b : ℝ))
      rw [hrel', abs_mul, abs_of_pos ha] at hbound
      have hlo : (a : ℝ) ≤ |(c : ℝ)| * (a : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hconeR ha.le
      exact (not_lt_of_ge (hlo.trans hbound)) hsum
    have hdelta : (∑ b : B, eb b * delta b) = 0 := by
      have hh : (∑ b : B, (eb b : ℝ) * (delta b : ℝ)) = 0 := by simpa [hc] using hrel'
      exact_mod_cast hh
    have heb0 := ternary_valuation_free delta
      (fun b h => haB ((sub_eq_zero.mp h) ▸ b.property))
      (fun b b' h => Subtype.ext (hval b.property b'.property h))
      heb hdelta
    have hsum0 : (∑ i : Unit ⊕ B, e i) = 0 := hc
    have hunit : e (Sum.inl ()) = 0 := by
      have hzero (b : B) : e (Sum.inr b) = 0 := congrFun heb0 b
      simpa [Fintype.sum_sum_type, hzero] using hsum0
    funext i
    cases i with
    | inl u => cases u; exact hunit
    | inr b => exact congrFun heb0 b
  have hx : Function.Injective x := by
    intro i j h
    exact hf.injective (congrArg (fun n : ℤ => (n : ℝ)) h)
  have hD : AddDissociated (↑(Finset.univ.image x) : Set ℤ) := by
    apply Erdos.Problem963.addDissociated_image_of_subset_sum_reflection f x
      hf.injective hx _ _ hf.image
    intro S T
    change (∑ i ∈ S, (x i : ℝ)) = (∑ i ∈ T, (x i : ℝ)) ↔
      (∑ i ∈ S, x i) = ∑ i ∈ T, x i
    simp only [← Int.cast_sum, Int.cast_inj]
  suffices Finset.univ.image x = insert a B by simpa only [this] using hD
  ext z
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    cases i with
    | inl _ => exact Finset.mem_insert_self _ _
    | inr b => exact Finset.mem_insert_of_mem b.property
  · intro hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_image.mpr ⟨Sum.inl (), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨Sum.inr ⟨z, hz⟩, Finset.mem_univ _, rfl⟩

private noncomputable def distanceCost (L : ℝ) (a b : ℤ) : ℝ :=
  |(b : ℝ) - a| / L

open Classical in
private noncomputable def nearbyLevels (Q : Finset ℤ) (L : ℝ) (u : ℝ) (a : ℤ) : Finset ℕ :=
  ((Q.erase a).filter (fun b => distanceCost L a b ≤ u)).image
    (fun b => padicValInt 2 (a - b))

private theorem sum_nearby_mass (Q : Finset ℤ) (v L : ℝ) (hL : 0 < L)
    (hnorm : ∀ a ∈ Q, ((a : ℝ) - v) / L ∈ Set.Icc 0 1) (j : ℕ) :
    (∑ a ∈ Q, halfPow (nearbyLevels Q L (halfPow j) a).card) ≤ (2 : ℝ)^j := by
  classical
  let hT : 0 < (2 : ℕ)^j := by positivity
  let g : ℤ → Fin (2^j) := fun a => gridIndex (2^j) hT (((a : ℝ) - v) / L)
  let C (k : Fin (2^j)) := Q.filter (fun a => g a = k)
  have hd (a b : ℤ) (ha : a ∈ Q) (hb : b ∈ Q) (h : g a = g b) :
      distanceCost L a b ≤ halfPow j := by
    have hv := abs_sub_le_inv_of_gridIndex_eq hT (hnorm b hb) (hnorm a ha) h.symm
    have hinner : ((b : ℝ) - v) / L - ((a : ℝ) - v) / L = ((b : ℝ) - a) / L := by ring
    rw [hinner, abs_div, abs_of_pos hL] at hv
    simpa [distanceCost, halfPow, div_pow] using hv
  have hsmall (k : Fin (2^j)) (a : ℤ) (ha : a ∈ C k) :
      valuationLevels (C k) a ⊆ nearbyLevels Q L (halfPow j) a := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨haQ, haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbQ, hbq⟩ := Finset.mem_filter.mp hb'
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, hbQ⟩, hd a b haQ hbQ (haq.trans hbq.symm)⟩)
  have hc (k : Fin (2^j)) :
      (∑ a ∈ C k, halfPow (nearbyLevels Q L (halfPow j) a).card) ≤ 1 := by
    calc
      _ ≤ ∑ a ∈ C k, halfPow (valuationLevels (C k) a).card := by
        exact Finset.sum_le_sum fun a ha => halfPow_mono (Finset.card_le_card (hsmall k a ha))
      _ ≤ 1 := kraft_integer (C k)
  calc
    _ = ∑ k : Fin (2^j), ∑ a ∈ C k, halfPow (nearbyLevels Q L (halfPow j) a).card := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ ≤ ∑ _k : Fin (2^j), (1 : ℝ) := Finset.sum_le_sum fun k _ => hc k
    _ = _ := by simp

/-- Lemma 2.1. A ratio-two block has fewer than four times two to the maximal
size of a dissociated subset. -/
theorem single_block_card_lt (Q : Finset ℤ) (r : ℕ) (u : ℝ) (hu : 0 < u)
    (hblock : ∀ x ∈ Q, (x : ℝ) ∈ Set.Icc u (2 * u))
    (hdim : ∀ B : Finset ℤ, B ⊆ Q → AddDissociated (B : Set ℤ) → B.card ≤ r) :
    Q.card < 4 * (2 : ℕ)^r := by
  classical
  by_contra! hm
  have hlarge : 1 < Q.card := lt_of_lt_of_le (by
    have hpos : 0 < (2 : ℕ)^r := by positivity
    omega) hm
  have hQ : Q.Nonempty := Finset.card_pos.mp (by omega)
  let v : ℝ := (Q.min' hQ : ℤ)
  let w : ℝ := (Q.max' hQ : ℤ)
  let L := w - v
  have hv (a : ℤ) (ha : a ∈ Q) : v ≤ (a : ℝ) := by
    dsimp [v]
    exact_mod_cast Q.min'_le a ha
  have hw (a : ℤ) (ha : a ∈ Q) : (a : ℝ) ≤ w := by
    dsimp [w]
    exact_mod_cast Q.le_max' a ha
  have hvw : v < w := by
    apply lt_of_le_of_ne (hv _ (Q.max'_mem hQ))
    intro he
    have heq : Q.min' hQ = Q.max' hQ := by
      dsimp [v] at he
      exact_mod_cast he
    have hle : Q.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => by
      have hx0 := Q.min'_le x hx
      have hx1 := Q.le_max' x hx
      have hy0 := Q.min'_le y hy
      have hy1 := Q.le_max' y hy
      omega)
    omega
  have hL : 0 < L := sub_pos.mpr hvw
  have hLlo : L ≤ v := by
    have hv0 := (hblock _ (Q.min'_mem hQ)).1
    have hw1 := (hblock _ (Q.max'_mem hQ)).2
    dsimp [L, v, w]
    linarith
  have hnorm (a : ℤ) (ha : a ∈ Q) : ((a : ℝ) - v) / L ∈ Set.Icc 0 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr (hv a ha)) hL.le,
      (div_le_one hL).mpr (sub_le_sub_right (hw a ha) _)⟩
  have hc (a b : ℤ) (ha : a ∈ Q) (hb : b ∈ Q) : distanceCost L a b ≤ 1 := by
    apply (div_le_one hL).mpr
    apply abs_le.mpr
    constructor <;> linarith [hv a ha, hv b hb, hw a ha, hw b hb]
  let lab (a b : ℤ) := padicValInt 2 (a - b)
  have hselection (a : ℤ) := exists_cheapest (Q.erase a) (lab a) (distanceCost L a) r
  choose B hB hBcard hBinj hBnear using hselection
  let cost (a : ℤ) : ℝ :=
    (∑ b ∈ B a, distanceCost L a b) + ((r - (B a).card : ℕ) : ℝ)
  let J := r + 3
  let n (a : ℤ) (i : ℕ) := (nearbyLevels Q L (halfPow (i + 1)) a).card
  have hdef (a : ℤ) (i : ℕ) :
      r - ((B a).filter (fun b => distanceCost L a b ≤ halfPow (i + 1))).card =
        r - n a i := by
    rw [hBnear]
    change r - min r (n a i) = r - n a i
    omega
  have hcost (a : ℤ) (ha : a ∈ Q) :
      cost a ≤ (r : ℝ) * halfPow J +
        ∑ i ∈ Finset.range J, halfPow (i + 1) * ((r - n a i : ℕ) : ℝ) := by
    have hb : (B a).card ≤ r := (hBcard a).trans_le (min_le_left _ _)
    have h := padded_cost_le (B a) (distanceCost L a) r J hb
      (fun b hb => hc a b ha (Finset.mem_of_mem_erase (hB a hb)))
    simpa only [cost, hdef] using h
  have hmoment (i : ℕ) :
      (∑ a ∈ Q, ((r - n a i : ℕ) : ℝ)) ≤ (Q.card : ℝ) * defectCap i :=
    sum_deficit_le Q (fun a => n a i) r i hm
      (sum_nearby_mass Q v L hL hnorm (i + 1))
  have hmass : (∑ a ∈ Q, cost a) ≤ (Q.card : ℝ) * (7 / 8) := by
    calc
      _ ≤ ∑ a ∈ Q, ((r : ℝ) * halfPow J +
          ∑ i ∈ Finset.range J, halfPow (i + 1) * ((r - n a i : ℕ) : ℝ)) :=
        Finset.sum_le_sum hcost
      _ = (Q.card : ℝ) * ((r : ℝ) * halfPow J) +
          ∑ i ∈ Finset.range J, halfPow (i + 1) * ∑ a ∈ Q, ((r - n a i : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      _ ≤ (Q.card : ℝ) * ((r : ℝ) * halfPow J) +
          ∑ i ∈ Finset.range J, halfPow (i + 1) * ((Q.card : ℝ) * defectCap i) := by
        gcongr with i
        · exact (halfPow_pos _).le
        · exact hmoment i
      _ ≤ _ := by
        have htail := mul_le_mul_of_nonneg_left (padded_tail_le r) (Nat.cast_nonneg Q.card)
        have hcap := mul_le_mul_of_nonneg_left (weighted_defectCap_le J) (Nat.cast_nonneg Q.card)
        have hterm (i : ℕ) :
            halfPow (i + 1) * ((Q.card : ℝ) * defectCap i) =
              (Q.card : ℝ) * (halfPow (i + 1) * defectCap i) := by ring
        simp_rw [hterm, ← Finset.mul_sum]
        exact (add_le_add htail hcap).trans_eq (by ring)
  obtain ⟨a, ha, haMin⟩ := Q.exists_min_image cost hQ
  have hsmall : cost a < 1 := by
    have hn : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
    have hsum : (Q.card : ℝ) * cost a ≤ ∑ b ∈ Q, cost b := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum fun b (hb : b ∈ Q) => haMin b hb)
    have h := (mul_le_mul_iff_of_pos_left hn).mp (hsum.trans hmass)
    linarith
  have hnon : 0 ≤ ∑ b ∈ B a, distanceCost L a b := by
    exact Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) hL.le
  have hcard : (B a).card = r := by
    have hle : (B a).card ≤ r := (hBcard a).trans_le (min_le_left _ _)
    by_contra! hh
    have hpad : (1 : ℝ) ≤ ((r - (B a).card : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ r - (B a).card by omega)
    dsimp [cost] at hsmall
    linarith
  have hdist : (∑ b ∈ B a, |(b : ℝ) - a|) < (a : ℝ) := by
    refine lt_of_lt_of_le ?_ (hLlo.trans (hv a ha))
    have h : (∑ b ∈ B a, distanceCost L a b) < 1 := by simpa [cost, hcard] using hsmall
    simp only [distanceCost, ← Finset.sum_div] at h
    simpa only [one_mul] using (div_lt_iff₀ hL).mp h
  have haB : a ∉ B a := fun haa => (Finset.mem_erase.mp (hB a haa)).1 rfl
  have hApos := hu.trans_le (hblock a ha).1
  have hd := short_pivot_dissociated a (B a) haB hApos (hBinj a) hdist
  have hs : (insert a (B a)) ⊆ Q :=
    Finset.insert_subset ha ((hB a).trans (Finset.erase_subset _ _))
  have hf := hdim (insert a (B a)) hs hd
  rw [Finset.card_insert_of_notMem haB, hcard] at hf
  omega

end Erdos963
