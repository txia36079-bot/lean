import Erdos963.Basic
import ErdosProblems.Erdos1b.Parameters

open scoped BigOperators

namespace Erdos963

/-- The base label family in Lemma 5.1. `q` is the reflected-graph modulus and
the second group consists of binary padding labels with a different residue mod `t + 1`. -/
def seedLabels {ι : Type*} (q t : ℕ) (c : ι → ℕ) : ι ⊕ Fin t → ℤ :=
  Sum.elim (fun i => (t + 1 : ℤ) * (c i : ℤ))
    (fun j => (t + 1 : ℤ) * (q : ℤ) * (2 : ℤ) ^ j.val + 1)

theorem affineDissociated_seedLabels {ι : Type*} [Fintype ι]
    {q t : ℕ} {c : ι → ℕ} (hq : 0 < q)
    (hc : Erdos1.BalancedModular q c) :
    AffineDissociated (seedLabels q t c) := by
  intro e he hbal hrel
  let ε : ι → ℤ := e ∘ Sum.inl
  let γ : Fin t → ℤ := e ∘ Sum.inr
  let X : ℤ := ∑ i, ε i * (c i : ℤ)
  let Y : ℤ := ∑ j, γ j * (2 : ℤ) ^ j.val
  let R : ℤ := ∑ j, γ j
  let s : ℤ := t + 1
  have heε : Ternary ε := fun i => he (Sum.inl i)
  have heγ : Ternary γ := fun j => he (Sum.inr j)
  have hb : (∑ i, ε i) + R = 0 := by
    simpa [Fintype.sum_sum_type, ε, R, γ] using hbal
  have hr : s * (X + q * Y) + R = 0 := by
    have hrel' :
        (∑ i, ε i * (s * (c i : ℤ))) +
          (∑ j, γ j * (s * (q : ℤ) * (2 : ℤ) ^ j.val + 1)) = 0 := by
      simpa [Fintype.sum_sum_type, seedLabels, ε, γ, s] using hrel
    calc
      _ = (∑ i, ε i * (s * (c i : ℤ))) +
          (∑ j, γ j * (s * (q : ℤ) * (2 : ℤ) ^ j.val + 1)) := by
        simp only [X, Y, R, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_one]
        have h₁ (i : ι) : s * (ε i * (c i : ℤ)) = ε i * (s * (c i : ℤ)) := by ring
        have h₂ (i : Fin t) : s * ((q : ℤ) * (γ i * (2 : ℤ) ^ i.val)) =
            γ i * (s * (q : ℤ) * (2 : ℤ) ^ i.val) := by ring
        simp only [h₁, h₂, add_assoc]
      _ = 0 := hrel'
  have hR : |R| ≤ (t : ℤ) := by simpa [R] using abs_sum_coeff_le heγ
  have hRdvd : s ∣ R := ⟨-(X + q * Y), by linear_combination hr⟩
  have hR0 : R = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hRdvd
    have hs : |s| = (t : ℤ) + 1 := abs_of_nonneg (by dsimp [s]; positivity)
    have hlt : |R| < |s| := by omega
    exact Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs] using hlt)
  have hεbal : (∑ i, ε i) = 0 := by simpa [hR0] using hb
  have hs : s ≠ 0 := by dsimp [s]; positivity
  have hXY : X + q * Y = 0 := by
    rw [hR0, add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hs
  have hXdiv : (q : ℤ) ∣ X := ⟨-Y, by linear_combination hXY⟩
  have hε0 := hc ε heε hεbal hXdiv
  have hX0 : X = 0 := by simp [X, hε0]
  have hY : Y = 0 := by
    rw [hX0, zero_add] at hXY
    exact (mul_eq_zero.mp hXY).resolve_left (by exact_mod_cast hq.ne')
  have hγ0 := Erdos1.binary_sum_eq_zero t γ heγ hY
  funext i
  cases i with
  | inl i => exact congrFun hε0 i
  | inr i => exact congrFun hγ0 i

/-- Adjoin the odd label `1` after doubling every existing label. -/
def doubleLabels {ι : Type*} (v : ι → ℤ) : ι ⊕ Unit → ℤ :=
  Sum.elim (fun i => 2 * v i) (fun _ => 1)

theorem AffineDissociated.doubleLabels {ι : Type*} [Fintype ι] {v : ι → ℤ}
    (hv : AffineDissociated v) : AffineDissociated (doubleLabels v) := by
  intro e he hbal hrel
  let ε : ι → ℤ := e ∘ Sum.inl
  let c := e (Sum.inr ())
  have heε : Ternary ε := fun i => he (Sum.inl i)
  have hc : |c| ≤ 1 := he (Sum.inr ())
  have hb : (∑ i, ε i) + c = 0 := by
    simpa [Fintype.sum_sum_type, ε, c] using hbal
  have hr : 2 * (∑ i, ε i * v i) + c = 0 := by
    have hr' : (∑ i, ε i * (2 * v i)) + c = 0 := by
      rw [Fintype.sum_sum_type] at hrel
      change (∑ i, ε i * (2 * v i)) + (∑ j : Unit, e (Sum.inr j) * 1) = 0 at hrel
      simpa [c] using hrel
    simpa only [show ∀ i, ε i * (2 * v i) = 2 * (ε i * v i) by intro i; ring,
      ← Finset.mul_sum] using hr'
  have hc0 : c = 0 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hc
    omega
  have hε0 := hv ε heε (by simpa [hc0] using hb) (by omega)
  funext j
  cases j with
  | inl i => exact congrFun hε0 i
  | inr u =>
    cases u
    exact hc0

theorem doubleLabels_weight {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    1 + (∑ i : ι ⊕ Unit, doubleLabels v i) = 2 * (1 + ∑ i, v i) := by
  simp [Fintype.sum_sum_type, doubleLabels, ← Finset.mul_sum]
  ring

/-- A modulus larger than the sum of the nonnegative labels preserves their
affine dissociation. -/
theorem balancedModular_of_affineDissociated {ι : Type*} [Fintype ι]
    {v : ι → ℕ} {p : ℕ}
    (hv : AffineDissociated (fun i => (v i : ℤ))) (hp : (∑ i, v i) < p) :
    Erdos1.BalancedModular p v := by
  intro e he hbal hdiv
  apply hv e he hbal
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  have hs : |∑ i, e i * (v i : ℤ)| ≤ (∑ i, (v i : ℤ)) := calc
    _ ≤ ∑ i, |e i * (v i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      simpa using mul_le_mul_of_nonneg_right (he i) (Int.natCast_nonneg (v i))
  have hp' : (∑ i, (v i : ℤ)) < (p : ℤ) := by exact_mod_cast hp
  exact Int.ofNat_lt.mp (by simpa only [Int.natAbs_natCast, Int.natCast_natAbs] using hs.trans_lt hp')


theorem AffineDissociated.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → ℤ} (hv : AffineDissociated v) (E : κ ≃ ι) :
    AffineDissociated (v ∘ E) := by
  intro e he hb hr
  let e' : ι → ℤ := e ∘ E.symm
  have h₁ : (∑ i, e' i) = ∑ j, e j := by
    exact Fintype.sum_equiv E.symm _ _ fun _ => rfl
  have h₂ : (∑ i, e' i * v i) = ∑ j, e j * (v ∘ E) j := by
    apply Fintype.sum_equiv E.symm
    intro j
    simp [e']
  have hz := hv e' (fun i => he (E.symm i)) (h₁.trans hb) (h₂.trans hr)
  funext j
  simpa [e'] using congrFun hz (E j)

/-- Repeat the doubling construction, preserving the ratio of the power of two
to the sum of labels plus one. -/
theorem exists_iterated_doubleLabels {r : ℕ} {v : Fin r → ℤ}
    (hv : AffineDissociated v) (hn : ∀ i, 0 ≤ v i) (k : ℕ) :
    ∃ w : Fin (r + k) → ℤ, AffineDissociated w ∧ (∀ i, 0 ≤ w i) ∧
      1 + (∑ i, w i) = (2 : ℤ) ^ k * (1 + ∑ i, v i) := by
  induction k with
  | zero => exact ⟨v, hv, hn, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, hwn, hwgt⟩ := ih
    let E : Fin (r + k + 1) ≃ Fin (r + k) ⊕ Unit :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique _ _))
    refine ⟨doubleLabels w ∘ E, hw.doubleLabels.comp_equiv E, ?_, ?_⟩
    · intro i
      change 0 ≤ doubleLabels w (E i)
      cases E i with
      | inl a => change 0 ≤ 2 * w a; exact mul_nonneg (by norm_num) (hwn a)
      | inr u => change (0 : ℤ) ≤ 1; norm_num
    · have hsum : (∑ i, (doubleLabels w ∘ E) i) =
          ∑ j : Fin (r + k) ⊕ Unit, doubleLabels w j :=
        Fintype.sum_equiv E _ _ fun _ => rfl
      calc
        _ = 1 + ∑ j : Fin (r + k) ⊕ Unit, doubleLabels w j := congrArg (1 + ·) hsum
        _ = _ := by rw [doubleLabels_weight, hwgt, pow_succ']; ring

/-- The dyadic scaling step hits any integer budget between its half and itself. -/
theorem exists_doubleLabels_in_budget {r M : ℕ} {v : Fin r → ℤ}
    (hv : AffineDissociated v) (hn : ∀ i, 0 ≤ v i)
    (hM : 1 + (∑ i, v i) ≤ (M : ℤ)) :
    ∃ k : ℕ, ∃ w : Fin (r + k) → ℤ, AffineDissociated w ∧ (∀ i, 0 ≤ w i) ∧
      1 + (∑ i, w i) = (2 : ℤ) ^ k * (1 + ∑ i, v i) ∧
      1 + (∑ i, w i) ≤ (M : ℤ) ∧ (M : ℤ) < 2 * (1 + ∑ i, w i) := by
  let W := 1 + (∑ i, v i)
  let t := W.toNat
  have hW : 0 < W := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)
    dsimp [W]
    omega
  have ht : 0 < t := by omega
  have htW : (t : ℤ) = W := Int.toNat_of_nonneg hW.le
  have htM : t ≤ M := by omega
  let k := Nat.log 2 (M / t)
  have hdiv : 1 ≤ M / t := (Nat.le_div_iff_mul_le ht).2 (by simpa using htM)
  have hklo : (2 : ℕ) ^ k ≤ M / t := Nat.pow_log_le_self _ (by omega)
  have hkhi : M / t < (2 : ℕ) ^ (k + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hlow := (Nat.le_div_iff_mul_le ht).mp hklo
  have hhigh := (Nat.div_lt_iff_lt_mul ht).mp hkhi
  obtain ⟨w, hw, hwp, hweight⟩ := exists_iterated_doubleLabels hv hn k
  refine ⟨k, w, hw, hwp, hweight, ?_, ?_⟩
  · rw [hweight]
    change (2 : ℤ) ^ k * W ≤ M
    rw [← htW]
    exact_mod_cast hlow
  · rw [hweight]
    change (M : ℤ) < 2 * ((2 : ℤ) ^ k * W)
    rw [← htW, ← mul_assoc, ← pow_succ']
    exact_mod_cast hhigh

end Erdos963
