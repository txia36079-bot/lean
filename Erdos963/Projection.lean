import Mathlib

open scoped BigOperators

namespace Erdos963

/-- An integer version of the projection bins, using frequencies on a finite prime grid. -/
def projectionBin {q : ℕ} (m : ℕ) (f : ZMod q) (a : ℤ) : ℕ :=
  m * (f * (a : ZMod q)).val / q

theorem projectionBin_lt {q m : ℕ} [NeZero q] (hm : 0 < m)
    (f : ZMod q) (a : ℤ) : projectionBin m f a < m := by
  apply (Nat.div_lt_iff_lt_mul (NeZero.pos q)).2
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm

private theorem int_sub_abs_le_div_of_bins_eq {q m x y : ℕ} (hq : 0 < q) (hm : 0 < m)
    (h : m * x / q = m * y / q) : |(x : ℤ) - (y : ℤ)| ≤ (q / m : ℕ) := by
  obtain hxy | hyx := le_total x y
  · have hEq := Nat.mod_add_div (m * x) q
    have hEq' := Nat.mod_add_div (m * y) q
    rw [← h] at hEq'
    have hmod := Nat.mod_lt (m * y) hq
    have hlt : m * (y - x) < q := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hxy))]
    have hu : y - x ≤ q / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; exact hlt.le)
    have hnat : ((y - x : ℕ) : ℤ) = (y : ℤ) - (x : ℤ) := by
      exact Int.ofNat_sub hxy
    omega
  · have hEq := Nat.mod_add_div (m * x) q
    have hEq' := Nat.mod_add_div (m * y) q
    rw [h] at hEq
    have hmod := Nat.mod_lt (m * x) hq
    have hlt : m * (x - y) < q := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hyx))]
    have hu : x - y ≤ q / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; exact hlt.le)
    have hnat : ((x - y : ℕ) : ℤ) = (x : ℤ) - (y : ℤ) := by
      exact Int.ofNat_sub hyx
    omega

open Classical in
/-- For distinct residues the number of frequencies producing a collision is at
most the size of one short interval of signed differences. -/
theorem card_projection_collisions_le {q m : ℕ} [Fact q.Prime]
    (hm : 0 < m) {a b : ℤ} (hab : (a : ZMod q) ≠ (b : ZMod q)) :
    (Finset.univ.filter fun f : ZMod q => projectionBin m f a = projectionBin m f b).card
      ≤ 2 * (q / m) + 1 := by
  classical
  let S : Finset (ZMod q) := Finset.univ.filter
    (fun f => projectionBin m f a = projectionBin m f b)
  let z : ZMod q := (a : ZMod q) - (b : ZMod q)
  let I : Finset ℤ := Finset.Icc (-(q / m : ℕ) : ℤ) (q / m : ℕ)
  have hI : I.card = 2 * (q / m) + 1 := by
    rw [Int.card_Icc]
    omega
  have hinj : Function.Injective (fun f : ZMod q => f * z) :=
    mul_left_injective₀ (sub_ne_zero.mpr hab)
  have hsub : S.image (· * z) ⊆ I.image (fun n : ℤ => (n : ZMod q)) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    let u := (g * (a : ZMod q)).val
    let v := (g * (b : ZMod q)).val
    have h' : m * u / q = m * v / q := (Finset.mem_filter.mp hg).2
    have hlt := abs_le.mp (int_sub_abs_le_div_of_bins_eq (NeZero.pos q) hm h')
    refine Finset.mem_image.mpr ⟨(u : ℤ) - (v : ℤ), Finset.mem_Icc.mpr hlt, ?_⟩
    simp [u, v, z, mul_sub]
  calc
    S.card = (S.image (· * z)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (I.image (fun n : ℤ => (n : ZMod q))).card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le.trans_eq hI


private theorem card_image_mul_energy_le {X Y : Type*} [DecidableEq Y]
    (A : Finset X) (f : X → Y) :
    A.card ^ 2 ≤ (A.image f).card *
      (∑ a ∈ A, ∑ b ∈ A, if f a = f b then (1 : ℕ) else 0) := by
  let U := A.image f
  let count := fun u => (A.filter (fun a => f a = u)).card
  have hmap : ∀ a ∈ A, f a ∈ U := fun a ha => Finset.mem_image_of_mem _ ha
  have hcard : A.card = ∑ u ∈ U, count u := Finset.card_eq_sum_card_fiberwise hmap
  have hh (u : Y) : (count u) ^ 2 = ∑ a ∈ A with f a = u, count (f a) := by
    rw [sq]
    trans (∑ a ∈ A.filter (fun a => f a = u), count u)
    · simp [count]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
  have hE :
      (∑ u ∈ U, count u ^ 2) = ∑ a ∈ A, ∑ b ∈ A, if f a = f b then (1 : ℕ) else 0 := by
    simp_rw [hh]
    rw [Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro a ha
    unfold count
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hab : f a = f b <;> simp [hab, Ne.symm]
  calc
    _ = (∑ u ∈ U, count u) ^ 2 := by rw [← hcard]
    _ ≤ U.card * ∑ u ∈ U, count u ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 count
    _ = _ := by rw [hE]

/-- A single frequency has at least a quarter as many nonempty bins as points. -/
theorem exists_dense_projection {q : ℕ} [Fact q.Prime] (A : Finset ℤ) (hA : A.Nonempty)
    (hlarge : A.card ≤ q)
    (hcast : (A : Set ℤ).InjOn (fun a : ℤ => (a : ZMod q))) :
    ∃ f : ZMod q, A.card ≤ 4 * (A.image (projectionBin A.card f)).card := by
  classical
  let m := A.card
  have hm : 0 < m := hA.card_pos
  let E : ZMod q → ℕ := fun f =>
    ∑ a ∈ A, ∑ b ∈ A, if projectionBin m f a = projectionBin m f b then 1 else 0
  let B : ℕ := 2 * (q / m) + 1
  have hpair (a b : ℤ) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
      (∑ f : ZMod q, if projectionBin m f a = projectionBin m f b then (1 : ℕ) else 0)
        ≤ B := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, B] using
      card_projection_collisions_le hm (fun h => hab (hcast ha hb h))
  have hdiag (a : ℤ) :
      (∑ f : ZMod q, if projectionBin m f a = projectionBin m f a then (1 : ℕ) else 0)
        = q := by simp [ZMod.card]
  have hrow (a : ℤ) (ha : a ∈ A) :
      (∑ b ∈ A, ∑ f : ZMod q, if projectionBin m f a = projectionBin m f b then (1 : ℕ) else 0)
        ≤ q + m * B := by
    rw [← Finset.add_sum_erase _ _ ha, hdiag]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _b ∈ A.erase a, B :=
        Finset.sum_le_sum fun b hb =>
          hpair a b ha (Finset.mem_of_mem_erase hb) (Ne.symm (Finset.mem_erase.mp hb).1)
      _ = (A.erase a).card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
  have hE : (∑ f : ZMod q, E f) ≤ m * (q + m * B) := by
    unfold E
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)))]
    simpa [m] using Finset.sum_le_sum hrow
  have hdiv : m * (q / m) ≤ q := by simpa [mul_comm] using Nat.div_mul_le_self q m
  have hB : q + m * B ≤ 4 * q := by
    dsimp [B]
    have hm' : m ≤ q := hlarge
    nlinarith
  have hmean : (∑ f : ZMod q, E f) ≤ q * (4 * m) := by
    exact hE.trans (by simpa [mul_comm, mul_left_comm] using Nat.mul_le_mul_left m hB)
  have hf : ∃ f, E f ≤ 4 * m := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ZMod q))
      (fun f _ => h f)
    simp [ZMod.card] at hlt
    exact (not_lt_of_ge hmean) hlt
  obtain ⟨f, hf⟩ := hf
  have hC := card_image_mul_energy_le A (projectionBin m f)
  change m ^ 2 ≤ (A.image (projectionBin m f)).card * E f at hC
  have ht := hC.trans (Nat.mul_le_mul_left _ hf)
  refine ⟨f, Nat.le_of_mul_le_mul_right ?_ hm⟩
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using ht

end Erdos963
