import Erdos963.FineGrid
import Erdos963.FiniteSelection
import Erdos963.PrimeCount

open scoped BigOperators

namespace Erdos963

/-- The numerical inputs to the finite construction of Theorem 4.2. -/
structure LocalBudget (m : ℕ) (C : ℝ) where
  T : ℕ
  B : ℕ
  K : ℕ
  H : ℕ
  P : ℕ
  g : ℕ
  v : Fin g → ℕ
  fine_pos : 0 < T
  width_pos : 0 < B
  coarse_pos : 0 < K
  small_pos : 0 < H
  large_pos : 0 < P
  label_pos : 0 < g
  fine_cover : m ≤ T * B
  small_nonempty : (primesInWindow H).Nonempty
  large_nonempty : (primesInWindow P).Nonempty
  majority : ∀ t, t ≤ (primesInWindow H).card → (primesInWindow H).card < 2 * t →
    (8 * T ^ 3) * (4 * 2 ^ t * (B / H ^ (t / 4) + 1)) < m
  sieve : ∀ h ∈ primesInWindow H, 2 * g * (B + (4 * P) ^ 2) * (8 * T ^ 3 * h) <
    (primesInWindow P).card * m
  distinct_primes : ∀ h ∈ primesInWindow H, ∀ p ∈ primesInWindow P, h ≠ p
  balanced_modular : ∀ p ∈ primesInWindow P, Erdos1.BalancedModular p v
  coarse_budget : ∀ h ∈ primesInWindow H, ∀ p ∈ primesInWindow P, ∀ d, 0 < d →
    m ≤ 64 * (K ^ 3 * h * p) * d → d ≤ m / (h * p) + 1 →
    Nat.log 2 d < h ∧
      (g : ℝ) * ((B : ℝ) / m) + (Nat.log 2 d : ℝ) * (1 / (K : ℝ) + (B : ℝ) / m) < 1 ∧
      blockLowerBound m - C ≤ ((g + Nat.log 2 d : ℕ) : ℝ)

open Classical in
private theorem half_primes_balance_nat {B H m W : ℕ} (A : Finset ℕ)
    (hA : A ⊆ Finset.range B) (hlarge : m ≤ W * A.card)
    (hH : 0 < H)
    (hbudget : ∀ t, t ≤ (primesInWindow H).card → (primesInWindow H).card < 2 * t →
      W * (4 * 2 ^ t * (B / H ^ (t / 4) + 1)) < m) :
    (primesInWindow H).card ≤ 2 * ((primesInWindow H).filter
      (fun h => ∀ b : ℕ, 2 * (A.filter (fun a => a ≡ b [MOD h])).card ≤ A.card)).card := by
  classical
  let good (h : ℕ) := ∀ b : ℕ, 2 * (A.filter (fun a => a ≡ b [MOD h])).card ≤ A.card
  let bad := (primesInWindow H).filter (fun h => ¬ good h)
  change (primesInWindow H).card ≤ 2 * ((primesInWindow H).filter good).card
  by_contra! h
  have hsum := Finset.card_filter_add_card_filter_not
    (s := primesInWindow H) (p := good)
  have hcard : (primesInWindow H).card < 2 * bad.card := by
    change ((primesInWindow H).filter good).card + bad.card = _ at hsum
    omega
  have hnonempty : bad.Nonempty := Finset.card_pos.mp (by omega)
  have hres (p : ℕ) (hp : p ∈ bad) :
      ∃ b : ℕ, A.card ≤ 2 * (A.filter (fun a => a ≡ b [MOD p])).card := by
    have hh := (Finset.mem_filter.mp hp).2
    change ¬ ∀ b : ℕ, 2 * (A.filter (fun a => a ≡ b [MOD p])).card ≤ A.card at hh
    push Not at hh
    obtain ⟨b, hb⟩ := hh
    exact ⟨b, hb.le⟩
  let res (p : ℕ) := if hp : p ∈ bad then (hres p hp).choose else 0
  have hlim := card_le_of_majority_residues A hA bad hnonempty
    (fun p hp => (mem_primesInWindow.mp (Finset.mem_filter.mp hp).1).2.2)
    res hH (fun p hp => (mem_primesInWindow.mp (Finset.mem_filter.mp hp).1).1.le)
    (fun p hp => by simpa [res, hp] using (hres p hp).choose_spec)
  exact (not_lt_of_ge (hlarge.trans (Nat.mul_le_mul_left W hlim)))
    (hbudget bad.card (Finset.card_filter_le _ _) hcard)

open Classical in
/-- Every fine cell of the required size has balanced fibers for half the small primes.
The integer shift changes the naming of residues and leaves every fiber size unchanged. -/
private theorem half_primes_balance_shift {B H m W : ℕ} (A : Finset (Fin B)) (J : ℤ)
    (hlarge : m ≤ W * A.card) (hH : 0 < H)
    (hbudget : ∀ t, t ≤ (primesInWindow H).card → (primesInWindow H).card < 2 * t →
      W * (4 * 2 ^ t * (B / H ^ (t / 4) + 1)) < m) :
    (primesInWindow H).card ≤ 2 * ((primesInWindow H).filter
      (fun h => ∀ b : ZMod h, 2 * (A.filter
        (fun i => ((J + (i.val : ℤ) : ℤ) : ZMod h) = b)).card ≤ A.card)).card := by
  classical
  let A' := A.map Fin.valEmbedding
  have hA' : A' ⊆ Finset.range B := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mpr i.isLt
  have hc : A'.card = A.card := Finset.card_map _
  have hhalf := half_primes_balance_nat A' hA' (by simpa [hc] using hlarge) hH hbudget
  refine hhalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro h hh
  obtain ⟨hp, hgood⟩ := Finset.mem_filter.mp hh
  refine Finset.mem_filter.mpr ⟨hp, ?_⟩
  have : NeZero h := ⟨(mem_primesInWindow.mp hp).2.2.ne_zero⟩
  intro b
  let r := (b - (J : ZMod h)).val
  have hr : (r : ZMod h) = b - (J : ZMod h) := ZMod.natCast_zmod_val _
  have heq (i : Fin B) : ((J + (i.val : ℤ) : ℤ) : ZMod h) = b ↔ i.val ≡ r [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff, hr, Int.cast_add, Int.cast_natCast]
    exact add_comm (J : ZMod h) (i.val : ZMod h) ▸ (eq_sub_iff_add_eq).symm
  have hmap : (A.filter (fun i => ((J + (i.val : ℤ) : ℤ) : ZMod h) = b)).map
      Fin.valEmbedding = A'.filter (fun a => a ≡ r [MOD h]) := by
    ext a
    simp only [A', Finset.mem_filter, Finset.mem_map, heq, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, ⟨hi, hr'⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hr'⟩
    · rintro ⟨⟨i, hi, rfl⟩, hr'⟩
      exact ⟨i, ⟨hi, hr'⟩, rfl⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  rw [hcard, ← hc]
  exact hgood r

open Classical in
private theorem pruning_keeps_half_density {m T : ℕ} (hT : 0 < T)
    (weight : FineIndex T → ℕ) (hsize : m ≤ 4 * ∑ c, weight c) :
    m ≤ 8 * ∑ c ∈ (Finset.univ.filter (fun c => m ≤ (8 * T ^ 3) * weight c)), weight c := by
  classical
  let keep := Finset.univ.filter (fun c => m ≤ (8 * T ^ 3) * weight c)
  let drop := Finset.univ.filter (fun c => ¬ m ≤ (8 * T ^ 3) * weight c)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (FineIndex T)))
    (p := fun c => m ≤ (8 * T ^ 3) * weight c) (f := weight)
  change ∑ c ∈ keep, weight c + ∑ c ∈ drop, weight c = ∑ c, weight c at hsplit
  have hnum : drop.card ≤ T ^ 3 := by
    have h := Finset.card_le_univ drop
    simpa [FineIndex, Fintype.card_prod, pow_succ, mul_assoc] using h
  have hweight : (8 * T ^ 3) * (∑ c ∈ drop, weight c) ≤ T ^ 3 * m := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _c ∈ drop, m := Finset.sum_le_sum (fun c hc =>
        (Nat.lt_of_not_le (Finset.mem_filter.mp hc).2).le)
      _ = drop.card * m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hnum
  have hh : 8 * (∑ c ∈ drop, weight c) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hT 3)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hweight
  change m ≤ 8 * ∑ c ∈ keep, weight c
  omega

open Classical in
/-- The two weighted selections leave a dense set of possible coarse pivots.
Every pivot has a fine-cell label family across the selected large modulus. -/
theorem exists_fine_pivots {m : ℕ} {C : ℝ} (Q : LocalBudget m C)
    (S : Finset ℕ) (hS : S ⊆ Finset.range m) (hdensity : m ≤ 4 * S.card)
    (ρ w : ℕ → ℝ)
    (hmarks : ∀ z ∈ S, ρ z ∈ Set.Icc 0 1 ∧ w z ∈ Set.Icc 0 1) :
    ∃ h ∈ primesInWindow Q.H, ∃ p ∈ primesInWindow Q.P, ∃ X : Finset ℤ,
      X.Nonempty ∧ X ⊆ S.image (fun z : ℕ => (z : ℤ)) ∧ m ≤ 64 * X.card ∧
      ∀ x₀ ∈ X, ∃ (z : Fin Q.g → ℤ) (b : ZMod h) (c : ZMod p),
        (∀ i, z i ∈ S.image (fun z : ℕ => (z : ℤ))) ∧
        (∀ i, (z i : ZMod h) = b) ∧ (x₀ : ZMod h) ≠ b ∧
        (∀ i, (z i : ZMod p) = c + (Q.v i : ZMod p)) ∧
        (∀ i j, dist (markedPoint m ρ w (z i).toNat)
          (markedPoint m ρ w (z j).toNat) ≤ (Q.B : ℝ) / m) ∧
        (∀ i, dist (markedPoint m ρ w x₀.toNat)
          (markedPoint m ρ w (z i).toNat) ≤ (Q.B : ℝ) / m) := by
  classical
  have hm : 0 < m := by
    obtain ⟨h, hh⟩ := Q.small_nonempty
    by_contra! hm
    have hm0 : m = 0 := by omega
    have hs := Q.sieve h hh
    have hz : (primesInWindow Q.P).card * m = 0 := Nat.mul_eq_zero.mpr (Or.inr hm0)
    omega
  let SF := (Finset.univ : Finset (Fin m)).filter (fun z => z.val ∈ S)
  have hSF : SF.map Fin.valEmbedding = S := by
    ext n
    constructor
    · intro hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hn
      exact (Finset.mem_filter.mp hi).2
    · intro hn
      let i : Fin m := ⟨n, Finset.mem_range.mp (hS hn)⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩, rfl⟩
  have hSFcard : SF.card = S.card := by rw [← hSF, Finset.card_map]
  let A := fineMembers Q.fine_pos Q.width_pos Q.fine_cover SF ρ w
  let wt (c : FineIndex Q.T) := (A c).card
  let offset (c : FineIndex Q.T) : ℤ := ((c.1.val * Q.B : ℕ) : ℤ)
  let point (c : FineIndex Q.T) (i : Fin Q.B) : ℤ := offset c + (i.val : ℤ)
  let Sint := S.image (fun z : ℕ => (z : ℤ))
  have hunpack {c i} (hi : i ∈ A c) :
      ∃ z : Fin m, z.val ∈ S ∧ fineKey Q.fine_pos Q.width_pos Q.fine_cover ρ w z = c ∧
        (z.val : ℤ) = point c i := by
    obtain ⟨z, hz, hk, he⟩ :=
      (mem_fineMembers_iff Q.fine_pos Q.width_pos Q.fine_cover SF ρ w c i).mp hi
    refine ⟨z, (Finset.mem_filter.mp hz).2, hk, ?_⟩
    change (z.val : ℤ) = ((c.1.val * Q.B : ℕ) : ℤ) + (i.val : ℤ)
    exact_mod_cast he
  have hmem {c i} (hi : i ∈ A c) : point c i ∈ Sint := by
    obtain ⟨z, hz, _, he⟩ := hunpack hi
    exact Finset.mem_image.mpr ⟨z.val, hz, he⟩
  let Φ (x : ℤ) := markedPoint m ρ w x.toNat
  have hdist {c i j} (hi : i ∈ A c) (hj : j ∈ A c) :
      dist (Φ (point c i)) (Φ (point c j)) ≤ (Q.B : ℝ) / m := by
    obtain ⟨z₁, h₁, hk₁, he₁⟩ := hunpack hi
    obtain ⟨z₂, h₂, hk₂, he₂⟩ := hunpack hj
    rw [← he₁, ← he₂]
    have hh₁ := hmarks _ h₁
    have hh₂ := hmarks _ h₂
    simpa [Φ] using fine_diameter_of_key_eq Q.fine_pos Q.width_pos Q.fine_cover
      ρ w z₁ z₂ hh₁.1 hh₂.1 hh₁.2 hh₂.2 (hk₁.trans hk₂.symm)
  let keep := Finset.univ.filter (fun c : FineIndex Q.T => m ≤ (8 * Q.T ^ 3) * wt c)
  have hkeep : m ≤ 8 * ∑ c ∈ keep, wt c := by
    apply pruning_keeps_half_density Q.fine_pos wt
    change m ≤ 4 * ∑ c, (A c).card
    rw [sum_card_fineMembers, hSFcard]
    exact hdensity
  let balance (c : FineIndex Q.T) (h : ℕ) :=
    ∀ b : ZMod h, 2 * ((A c).filter
      (fun i => ((offset c + (i.val : ℤ) : ℤ) : ZMod h) = b)).card ≤ (A c).card
  have hrow (c : FineIndex Q.T) (hc : c ∈ keep) :
      (primesInWindow Q.H).card ≤
        2 * ((primesInWindow Q.H).filter (balance c)).card := by
    exact half_primes_balance_shift (A c) (offset c) (Finset.mem_filter.mp hc).2
      Q.small_pos Q.majority
  obtain ⟨h, hh, hweight⟩ :=
    exists_weighted_column keep (primesInWindow Q.H) Q.small_nonempty wt balance hrow
  let balanced := keep.filter (balance · h)
  have hbalanced_mem {c : FineIndex Q.T} (hc : c ∈ balanced) :
      c ∈ keep ∧ balance c h := Finset.mem_filter.mp hc
  have hweight' : (∑ c ∈ keep, wt c) ≤ 2 * (∑ c ∈ balanced, wt c) := by
    simpa only [balanced] using hweight
  have hbalanced : m ≤ 16 * ∑ c ∈ balanced, wt c := by omega
  have hhprime := (mem_primesInWindow.mp hh).2.2
  have : NeZero h := ⟨hhprime.ne_zero⟩
  have hRdata (c : FineIndex Q.T) : ∃ (b : ZMod h) (R : Finset (Fin Q.B)),
      c ∈ balanced →
      R ⊆ A c ∧
      (∀ i ∈ R, ((offset c + (i.val : ℤ) : ℤ) : ZMod h) = b) ∧
      (∀ i ∈ A c \ R, ((offset c + (i.val : ℤ) : ℤ) : ZMod h) ≠ b) ∧
      (A c).card ≤ h * R.card ∧ (A c).card ≤ 2 * (A c \ R).card := by
    by_cases hc : c ∈ balanced
    · obtain ⟨b, R, hhR⟩ :=
        exists_balanced_residue_subset (A c) (offset c) (hbalanced_mem hc).2
      exact ⟨b, R, fun _ => hhR⟩
    · exact ⟨0, ∅, fun h => (hc h).elim⟩
  choose b R hR using hRdata
  let fits (c : FineIndex Q.T) (p : ℕ) := RepresentsTranslate (R c) (offset c) p Q.v
  have hfit (c : FineIndex Q.T) (hc : c ∈ balanced) :
      (primesInWindow Q.P).card ≤ 2 * ((primesInWindow Q.P).filter (fits c)).card := by
    have hcsize : m ≤ (8 * Q.T ^ 3) * (A c).card :=
      (Finset.mem_filter.mp (hbalanced_mem hc).1).2
    have hRsize : m ≤ (8 * Q.T ^ 3 * h) * (R c).card := calc
      _ ≤ (8 * Q.T ^ 3) * (A c).card := hcsize
      _ ≤ (8 * Q.T ^ 3) * (h * (R c).card) := Nat.mul_le_mul_left _ (hR c hc).2.2.2.1
      _ = _ := by simp only [Nat.mul_assoc]
    have hRnonempty : (R c).Nonempty := Finset.card_pos.mp (by
      by_contra! hn
      have hz : (R c).card = 0 := by omega
      rw [hz, Nat.mul_zero] at hRsize
      omega)
    have hsieve : 2 * Q.g * (Q.B + (4 * Q.P) ^ 2) <
        (primesInWindow Q.P).card * (R c).card := by
      refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (8 * Q.T ^ 3 * h))
      calc
        _ < (primesInWindow Q.P).card * m := Q.sieve h hh
        _ ≤ (primesInWindow Q.P).card * ((8 * Q.T ^ 3 * h) * (R c).card) :=
          Nat.mul_le_mul_left _ hRsize
        _ = _ := by ring
    apply half_primes_represent_translate (Nat.succ_le_of_lt Q.width_pos)
      (show 1 ≤ 4 * Q.P by have := Q.large_pos; omega)
      (R c) (offset c) hRnonempty (primesInWindow Q.P)
      (fun p hp => ⟨(mem_primesInWindow.mp hp).2.2, (mem_primesInWindow.mp hp).2.1⟩)
      Q.v Q.label_pos
    exact_mod_cast hsieve
  obtain ⟨p, hp, hpweight⟩ :=
    exists_weighted_column balanced (primesInWindow Q.P) Q.large_nonempty wt fits hfit
  let rows := balanced.filter (fits · p)
  have hpweight' : (∑ c ∈ balanced, wt c) ≤ 2 * (∑ c ∈ rows, wt c) := by
    simpa [rows, Finset.sum_filter] using hpweight
  have hrows : m ≤ 32 * ∑ c ∈ rows, wt c := by omega
  let remaining (c : FineIndex Q.T) := ((A c) \ R c).image (point c)
  let X := rows.biUnion remaining
  have hremainingCard (c : FineIndex Q.T) : (remaining c).card = ((A c) \ R c).card := by
    apply Finset.card_image_of_injOn
    intro i _ j _ he
    apply Fin.ext
    change offset c + (i.val : ℤ) = offset c + (j.val : ℤ) at he
    exact_mod_cast (add_left_cancel he)
  have hXcard : X.card = ∑ c ∈ rows, (remaining c).card := by
    apply Finset.card_biUnion
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro x hxc hxd
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp hxc
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hxd
    obtain ⟨u, _, hku, heu⟩ := hunpack (Finset.mem_sdiff.mp hi).1
    obtain ⟨z, _, hkz, hez⟩ := hunpack (Finset.mem_sdiff.mp hj).1
    have he : u = z := by
      apply Fin.ext
      exact_mod_cast ((heu.trans hie).trans (hez.trans hje).symm)
    exact hcd ((he ▸ hku).symm.trans hkz)
  have hrem : (∑ c ∈ rows, wt c) ≤ 2 * X.card := by
    rw [hXcard, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    rw [hremainingCard]
    exact (hR c (Finset.mem_filter.mp hc).1).2.2.2.2
  have hsize : m ≤ 64 * X.card := by omega
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hXS : X ⊆ Sint := by
    intro x hx
    obtain ⟨c, _, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
    exact hmem (Finset.mem_sdiff.mp hi).1
  refine ⟨h, hh, p, hp, X, hX, hXS, hsize, ?_⟩
  intro x₀ hx₀
  obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.mp hx₀
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hcb := (Finset.mem_filter.mp hc).1
  have hcp : fits c p := (Finset.mem_filter.mp hc).2
  obtain ⟨a, ha⟩ := hcp
  choose i hi hrel using ha
  have hiA (k : Fin Q.g) : i k ∈ A c := (hR c hcb).1 (hi k)
  refine ⟨fun k => point c (i k), b c, a, fun k => hmem (hiA k), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k => (hR c hcb).2.1 (i k) (hi k)
  · exact (hR c hcb).2.2.1 j hj
  · exact hrel
  · exact fun k l => hdist (hiA k) (hiA l)
  · exact fun k => hdist (Finset.mem_sdiff.mp hj).1 (hiA k)

end Erdos963
