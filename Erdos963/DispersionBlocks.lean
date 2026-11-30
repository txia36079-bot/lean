import Erdos963.DyadicAssembly

namespace Erdos963

private theorem exists_order_prefix {S : Finset ℕ} {s : ℕ} (hs : 0 < s) (hsS : s ≤ S.card) :
    ∃ u ∈ S, (S.filter (· ≤ u)).card = s := by
  classical
  let e := S.orderIsoOfFin (k := S.card) rfl
  let j : Fin S.card := ⟨s - 1, by omega⟩
  let u : ℕ := (e j : S).val
  have hu : u ∈ S := (e j).property
  let F : Finset (Fin S.card) := Finset.Iic j
  have hF : F.card = s := by
    dsimp [F]
    rw [Fin.card_Iic]
    dsimp [j]
    omega
  let f : Fin S.card → ℕ := fun i => (e i : S).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfilter : F.image f = S.filter (· ≤ u) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hij : i ≤ j := Finset.mem_Iic.mp hi
      exact Finset.mem_filter.mpr ⟨(e i).property, e.monotone hij⟩
    · intro hx
      obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
      let i := e.symm ⟨x, hxS⟩
      have hi : e i = ⟨x, hxS⟩ := e.apply_symm_apply _
      have hij : i ≤ j := by
        apply e.le_iff_le.mp
        rw [hi]
        exact hxu
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Iic.mpr hij, congrArg Subtype.val hi⟩
  refine ⟨u, hu, ?_⟩
  rw [← hfilter, Finset.card_image_of_injective F hf, hF]

/-- Extract consecutive blocks of a fixed size, skipping at most one doubling
interval between blocks. -/
theorem exists_doubling_blocks {S : Finset ℕ} {s D k : ℕ} (hs : 0 < s)
    (hfib : ∀ u ∈ S, (S.filter (fun a => u < a ∧ a ≤ 2 * u)).card ≤ D)
    (hcard : k * s + (k - 1) * D ≤ S.card) :
    ∃ A : Fin k → Finset ℕ,
      (∀ i, A i ⊆ S ∧ (A i).card = s) ∧
      (∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, 2 * x < y) := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    have hsS : s ≤ S.card := by
      rw [Nat.succ_mul] at hcard
      omega
    obtain ⟨u, hu, hprefix⟩ := exists_order_prefix hs hsS
    let A₀ := S.filter (· ≤ u)
    let R := S.filter (2 * u < ·)
    let G := S.filter (fun a => u < a ∧ a ≤ 2 * u)
    have hG : G.card ≤ D := hfib u hu
    have hR : R ⊆ S := Finset.filter_subset _ _
    have hG' : G = (S.filter (fun a => ¬ a ≤ u)).filter (· ≤ 2 * u) := by
      ext x
      simp only [G, Finset.mem_filter, not_le]
      tauto
    have hR' : R = (S.filter (fun a => ¬ a ≤ u)).filter (fun a => ¬ a ≤ 2 * u) := by
      ext x
      simp only [R, Finset.mem_filter, not_le]
      constructor
      · rintro ⟨hx, hx2⟩
        exact ⟨⟨hx, by omega⟩, hx2⟩
      · rintro ⟨⟨hx, _⟩, hx2⟩
        exact ⟨hx, hx2⟩
    have hpartition : A₀.card + G.card + R.card = S.card := by
      rw [hG', hR', add_assoc, Finset.card_filter_add_card_filter_not]
      exact Finset.card_filter_add_card_filter_not (s := S) (· ≤ u)
    have hRfib (v : ℕ) (hv : v ∈ R) :
        (R.filter (fun a => v < a ∧ a ≤ 2 * v)).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hR)).trans (hfib v (hR hv))
    have hRcard : k * s + (k - 1) * D ≤ R.card := by
      change A₀.card = s at hprefix
      rw [hprefix] at hpartition
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_mul, Nat.succ_sub_one] at hcard ⊢
        omega
    obtain ⟨L, hL, hsep⟩ := ih hRfib hRcard
    refine ⟨Fin.cons A₀ L, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact ⟨Finset.filter_subset _ _, hprefix⟩
      | succ i => exact ⟨(hL i).1.trans hR, (hL i).2⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact False.elim ((lt_irrefl _) hij)
        | succ j =>
          intro x hx y hy
          have hxu : x ≤ u := (Finset.mem_filter.mp hx).2
          have hyu : 2 * u < y := (Finset.mem_filter.mp ((hL j).1 hy)).2
          omega
      | succ i =>
        induction j using Fin.cases with
        | zero => exact False.elim (Fin.not_lt_zero _ hij)
        | succ j =>
          exact hsep i j (Fin.succ_lt_succ_iff.mp hij)

theorem exists_dispersion_blocks (P : Finset ℕ)
    (hdisp : ∀ u ∈ P, 64 * (P.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ P.card)
    {s : ℕ} (hs : 0 < s) (hsP : 64 * s + 63 * (P.card / 64) ≤ P.card) :
    ∃ L : Fin 64 → Finset ℕ,
      (∀ i, L i ⊆ P ∧ (L i).card = s) ∧
      (∀ i j, i < j → ∀ x ∈ L i, ∀ y ∈ L j, 2 * x < y) := by
  apply exists_doubling_blocks (D := P.card / 64) hs _ (by simpa using hsP)
  intro u hu
  have hbound : (P.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ P.card / 64 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by simpa [Nat.mul_comm] using hdisp u hu)
  refine (Finset.card_le_card ?_).trans hbound
  intro x hx
  have hx' := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx'.1, hx'.2.1.le, hx'.2.2⟩

/-- For singleton blocks the selected point itself uses one unit of the
doubling-interval capacity. -/
theorem exists_dispersion_singletons (P : Finset ℕ) (hP : P.Nonempty)
    (hdisp : ∀ u ∈ P, 64 * (P.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ P.card) :
    ∃ y : Fin 64 → ℕ, (∀ r, y r ∈ P) ∧ (∀ i j, i < j → 2 * y i < y j) := by
  classical
  let D := P.card / 64
  have hD (u : ℕ) (hu : u ∈ P) : (P.filter (fun a => u ≤ a ∧ a ≤ 2 * u)).card ≤ D :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by simpa [Nat.mul_comm] using hdisp u hu)
  have hG (u : ℕ) (hu : u ∈ P) :
      (P.filter (fun a => u < a ∧ a ≤ 2 * u)).card + 1 ≤ D := by
    let G := P.filter (fun a => u < a ∧ a ≤ 2 * u)
    have hnot : u ∉ G := by simp [G]
    have hsub : insert u G ⊆ P.filter (fun a => u ≤ a ∧ a ≤ 2 * u) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hG
      · exact Finset.mem_filter.mpr ⟨hu, le_rfl, by omega⟩
      · have hh := Finset.mem_filter.mp hG
        exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1.le, hh.2.2⟩
    have hc := (Finset.card_le_card hsub).trans (hD u hu)
    simpa [Finset.card_insert_of_notMem hnot] using hc
  have hDpos : 0 < D := by
    obtain ⟨u, hu⟩ := hP
    have h := hG u hu
    omega
  have hDN : 64 * D ≤ P.card := Nat.mul_div_le _ _
  have hcard : 64 * 1 + (64 - 1) * (D - 1) ≤ P.card := by
    omega
  obtain ⟨L, hL, hsep⟩ :=
    exists_doubling_blocks (S := P) (s := 1) (D := D - 1) (k := 64) (by norm_num)
      (fun u hu => by have := hG u hu; omega) hcard
  have hnon (r : Fin 64) : (L r).Nonempty := Finset.card_pos.mp (by rw [(hL r).2]; decide)
  let y (r : Fin 64) := (hnon r).choose
  have hy (r : Fin 64) : y r ∈ L r := (hnon r).choose_spec
  exact ⟨y, fun r => (hL r).1 (hy r), fun i j hij => hsep i j hij _ (hy i) _ (hy j)⟩

end Erdos963
