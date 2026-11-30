import Erdos963.DyadicArithmetic
import Erdos963.DyadicBlocks
import Erdos963.IntegerProjection
import Erdos963.IntegerReduction

open Filter
open scoped BigOperators

namespace Erdos963

private def blockIndex (a : ℤ) : ℕ := Nat.log 2 a.toNat

private def dyadicBlock (A : Finset ℤ) (j : ℕ) : Finset ℤ :=
  A.filter (fun a => blockIndex a = j)

private theorem dyadicBlock_subset (A : Finset ℤ) (j : ℕ) : dyadicBlock A j ⊆ A :=
  Finset.filter_subset _ _

private theorem dyadicBlock_bounds {A : Finset ℤ} {a : ℤ} {j : ℕ}
    (hA : ∀ a ∈ A, 0 < a) (ha : a ∈ dyadicBlock A j) :
    (a : ℝ) ∈ Set.Icc ((2 : ℝ) ^ j) (2 * (2 : ℝ) ^ j) := by
  obtain ⟨haA, hidx⟩ := Finset.mem_filter.mp ha
  have hapos := hA a haA
  have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hapos.le
  have hnat : 0 < a.toNat := by
    exact_mod_cast (show (0 : ℝ) < (a.toNat : ℝ) by rw [hcast]; exact_mod_cast hapos)
  have hlow := Nat.pow_log_le_self 2 hnat.ne'
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a.toNat
  change Nat.log 2 a.toNat = j at hidx
  rw [hidx] at hlow hhi
  rw [← hcast]
  refine ⟨by exact_mod_cast hlow, ?_⟩
  rw [← pow_succ']
  exact_mod_cast hhi.le

private theorem exists_block_point {A : Finset ℤ} {j : ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hj : j ∈ A.image blockIndex) :
    ∃ a ∈ A, (2 : ℝ) ^ j ≤ (a : ℝ) ∧ (a : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
  obtain ⟨a, ha, hidx⟩ := Finset.mem_image.mp hj
  have hbounds := dyadicBlock_bounds hA (Finset.mem_filter.mpr ⟨ha, hidx⟩)
  exact ⟨a, ha, hbounds.1, by simpa only [pow_succ'] using hbounds.2⟩

/-- The eventual single-block estimate implies the stated global bound on
positive integers by choosing a heavy block or well-separated higher blocks. -/
private theorem positive_integer_bound_of_local (hlocal : LocalBound42 4) :
    IntegerTheorem13 true := by
  classical
  obtain ⟨C, N, hSingle⟩ := exists_dissociated_intBlock_of_localBound hlocal
  obtain ⟨n₀, hEventually⟩ := eventually_atTop.1 (eventually_dyadic_parameters (max 1 N))
  let C' := max 0 C + 6
  refine ⟨C', max 1 n₀, ?_⟩
  intro A hA hsign
  have hpos : ∀ a ∈ A, 0 < a := hsign rfl
  let n := A.card
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let L := Real.logb 2 n
  let ell := Real.logb 2 L
  obtain ⟨hL, hlog, hlarge, hmain⟩ := hEventually n (by dsimp [n]; omega)
  change 16 ≤ L at hL
  change Real.logb 2 (18 * L) ≤ L / 2 at hlog
  change 18 * L * ((max 1 N : ℕ) : ℝ) ≤ (n : ℝ) at hlarge
  change lowerBound n ≤ 2 * L at hmain
  have hLpos : 0 < L := by linarith
  have hell : 1 ≤ ell := calc
    _ = Real.logb 2 2 := logb_two_two.symm
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hellPos : 0 < ell := by linarith
  have hellL : ell ≤ L := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hLpos
      (show L ≤ 18 * L by linarith)
    change ell ≤ _ at hh
    linarith
  have helllog : 0 ≤ Real.logb 2 ell := Real.logb_nonneg (by norm_num) hell
  have hC' : C + 6 ≤ C' := add_le_add (le_max_right _ _) le_rfl
  have hC'0 : 0 ≤ C' := by dsimp [C']; positivity
  let I := A.image blockIndex
  let s := ⌈6 * L⌉₊
  let H := ⌈8 * ell⌉₊
  have hs : 6 * L ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : (s : ℝ) < 6 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hH : 8 * ell ≤ (H : ℝ) := Nat.le_ceil _
  have hH' : (H : ℝ) < 8 * ell + 1 := Nat.ceil_lt_add_one (by positivity)
  have use_single (j : ℕ) (d : ℝ) (hd : 0 < d) (hdL : d ≤ 18 * L)
      (hratio : (n : ℝ) ≤ d * ((dyadicBlock A j).card : ℝ)) :
      ∃ B ⊆ dyadicBlock A j, AddDissociated (B : Set ℤ) ∧
        blockLowerBound (dyadicBlock A j).card - C ≤ (B.card : ℝ) ∧
        lowerBound n ≤ blockLowerBound (dyadicBlock A j).card + Real.logb 2 d + 1 -
          Real.logb 2 ell := by
    let P := dyadicBlock A j
    have hPsub : P ⊆ A := dyadicBlock_subset A j
    have hPpos : 0 < P.card := by
      by_contra! hh
      have hz : P.card = 0 := by omega
      change (n : ℝ) ≤ d * (P.card : ℝ) at hratio
      simp [hz] at hratio
      linarith
    have hthreshold : N ≤ P.card := by
      have h1 : (18 * L) * (N : ℝ) ≤ (18 * L) * (P.card : ℝ) := calc
        _ ≤ 18 * L * ((max 1 N : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right 1 N) (by positivity)
        _ ≤ (n : ℝ) := hlarge
        _ ≤ d * (P.card : ℝ) := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right hdL (by positivity)
      exact_mod_cast (le_of_mul_le_mul_left h1 (by positivity : 0 < 18 * L))
    obtain ⟨B, hB, hBd, hBsize⟩ := hSingle P ((2 : ℝ) ^ j) hthreshold
      (by positivity) (fun a ha => dyadicBlock_bounds hpos ha)
    have hlogd := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hd hdL).trans hlog
    exact ⟨B, hB, hBd, hBsize,
      lowerBound_le_blockLowerBound hPpos (Finset.card_le_card hPsub) hd hratio (by linarith) hlogd⟩
  by_cases hFew : I.card ≤ s
  · have hsum : n = ∑ j ∈ I, (dyadicBlock A j).card :=
      Finset.card_eq_sum_card_image blockIndex A
    obtain ⟨j, _, hj⟩ | ⟨j, _, hj, hTail⟩ :=
      exists_heavy_block_or_tail I (fun j => (dyadicBlock A j).card) (H := H) hn hFew hsum
    · have hratio : (n : ℝ) ≤ (18 * ell) * ((dyadicBlock A j).card : ℝ) := calc
        _ ≤ (2 * (H : ℝ)) * ((dyadicBlock A j).card : ℝ) := by exact_mod_cast hj
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      obtain ⟨B, hB, hBd, hBsize, hcompare⟩ := use_single j (18 * ell) (by positivity)
        (by linarith) hratio
      refine ⟨B, hB.trans (dyadicBlock_subset A j), hBd, ?_⟩
      linarith [logb_two_mul_le hellPos]
    · have hratio : (n : ℝ) ≤ (18 * L) * ((dyadicBlock A j).card : ℝ) := calc
        _ ≤ (2 * (s : ℝ)) * ((dyadicBlock A j).card : ℝ) := by exact_mod_cast hj
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      obtain ⟨B, hB, hBd, hBsize, hcompare⟩ := use_single j (18 * L) (by positivity)
        le_rfl hratio
      have hBA := hB.trans (dyadicBlock_subset A j)
      by_cases hBlarge : 2 * L ≤ (B.card : ℝ)
      · exact ⟨B, hBA, hBd, by linarith⟩
      · let d := ⌈Real.logb 2 (8 * L)⌉₊
        have h8log : Real.logb 2 (8 * L) = 3 + ell := by
          rw [Real.logb_mul (by norm_num : (8 : ℝ) ≠ 0) hLpos.ne',
            show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, logb_two_pow]
          rfl
        have hdsmall : (d : ℝ) < ell + 4 := by
          have h₁ := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (8 * L) by rw [h8log]; linarith)
          change (d : ℝ) < _ at h₁
          linarith
        have hdpow : 8 * L ≤ (2 : ℝ) ^ d := by
          rw [← Real.rpow_natCast]
          exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (Nat.le_ceil _)
        let T := I.filter (fun i => j + d ≤ i)
        have hT : H ≤ d + T.card := hTail.trans (card_tail_ge I j d)
        obtain ⟨J, hJT, hJ, hgap⟩ := exists_third_spaced T
        have hJsize : ell ≤ (J.card : ℝ) := by
          have ht : (H : ℝ) ≤ d + T.card := by exact_mod_cast hT
          have htc : (T.card : ℝ) ≤ 3 * J.card := by exact_mod_cast hJ
          linarith
        have hmass : (∑ b ∈ B, |(b : ℝ)|) ≤ 2 * (2 : ℝ) ^ j * (B.card : ℝ) := calc
          _ ≤ ∑ _b ∈ B, 2 * (2 : ℝ) ^ j := by
            apply Finset.sum_le_sum
            intro b hb
            have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hpos b (hBA hb)
            rw [abs_of_pos hbpos]
            exact (dyadicBlock_bounds hpos (hB hb)).2
          _ = _ := by simp [mul_comm]
        have hsum : (∑ b ∈ B, |(b : ℝ)|) < (2 : ℝ) ^ j * (4 * L) := by
          refine hmass.trans_lt ?_
          have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hBlarge)
            (show 0 < 2 * (2 : ℝ) ^ j by positivity)
          nlinarith
        obtain ⟨D, hDA, hDd, hDcard⟩ := exists_extend_spaced_blocks A B J hBA hBd
          (fun k hk => exists_block_point hpos (Finset.mem_filter.mp (hJT hk)).1) hgap (by
            intro k hk
            have hk' := (Finset.mem_filter.mp (hJT hk)).2
            refine hsum.trans_le ?_
            have hkp : (2 : ℝ) ^ (j + d) ≤ 2 ^ k :=
              pow_le_pow_right₀ (by norm_num) hk'
            rw [pow_add] at hkp
            have hscaled := mul_le_mul_of_nonneg_left hdpow (show 0 ≤ (2 : ℝ) ^ j by positivity)
            linarith)
        have hDc : (D.card : ℝ) = B.card + J.card := by exact_mod_cast hDcard
        refine ⟨D, hDA, hDd, ?_⟩
        have hlog' := logb_two_mul_le hLpos
        change Real.logb 2 (18 * L) ≤ 5 + ell at hlog'
        linarith
  · obtain ⟨J, hJI, hJcard, hgap⟩ := exists_third_spaced I
    obtain ⟨D, hDA, hDd, hDcard⟩ := exists_extend_spaced_blocks A ∅ J (by simp)
      (by simp) (fun j hj => exists_block_point hpos (hJI hj)) hgap (by
        intro j _
        simp)
    have hSc : (s : ℝ) ≤ I.card := by exact_mod_cast Nat.le_of_lt (lt_of_not_ge hFew)
    have hJc : (I.card : ℝ) ≤ 3 * J.card := by exact_mod_cast hJcard
    have hDc : (D.card : ℝ) = J.card := by simpa using congrArg (fun x : ℕ => (x : ℝ)) hDcard
    exact ⟨D, hDA, hDd, by linarith⟩

/-- The doubly marked local estimate gives the manuscript's global theorem. -/
theorem theorem13_of_localBound42 (hlocal : LocalBound42 4) : Theorem13 :=
  theorem13_of_integerTheorem13 (integerTheorem13_of_positive (positive_integer_bound_of_local hlocal))

end Erdos963
