import Erdos963.SingleBlockAux

open scoped BigOperators

namespace Erdos963.SingleBlock

private theorem deficit_le (r s c : ℕ) :
    ((r - s : ℕ) : ℝ) ≤ (c : ℝ) + (2 : ℝ)^r * halfPow s * halfPow (c + 1) := by
  by_cases hc : r - s ≤ c
  · have hh : ((r - s : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact hh.trans (le_add_of_nonneg_right (by positivity [halfPow_pos s, halfPow_pos (c + 1)]))
  · let e := r - s - c - 1
    have hde : r - s = c + (e + 1) := by dsimp [e]; omega
    have hr : r = e + s + (c + 1) := by dsimp [e]; omega
    have he : e + 1 ≤ (2 : ℕ)^e := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have heR : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ)^e := by exact_mod_cast he
    have hprod : (2 : ℝ)^r * halfPow s * halfPow (c + 1) = (2 : ℝ)^e := by
      rw [hr, pow_add, pow_add]
      calc
        _ = (2 : ℝ)^e * (halfPow s * (2 : ℝ)^s) *
            (halfPow (c + 1) * (2 : ℝ)^(c + 1)) := by ring
        _ = _ := by rw [halfPow_mul_two_pow, halfPow_mul_two_pow, mul_one, mul_one]
    rw [hprod, hde, Nat.cast_add]
    linarith

noncomputable def defectCap : ℕ → ℝ
  | 0 => 1 / 4
  | 1 => 1 / 2
  | i + 2 => (i : ℝ) + 1

theorem sum_deficit_le {α : Type*} (Q : Finset α) (s : α → ℕ) (r i : ℕ)
    (hm : 4 * (2 : ℕ)^r ≤ Q.card)
    (hsum : (∑ a ∈ Q, halfPow (s a)) ≤ (2 : ℝ)^(i + 1)) :
    (∑ a ∈ Q, ((r - s a : ℕ) : ℝ)) ≤ (Q.card : ℝ) * defectCap i := by
  have hmR : (4 : ℝ) * 2^r ≤ (Q.card : ℝ) := by exact_mod_cast hm
  have hbound (c : ℕ) :
      (∑ a ∈ Q, ((r - s a : ℕ) : ℝ)) ≤
        (Q.card : ℝ) * ((c : ℝ) + ((2 : ℝ)^(i + 1) * halfPow (c + 1)) / 4) := by
    calc
      _ ≤ ∑ a ∈ Q, ((c : ℝ) + (2 : ℝ)^r * halfPow (s a) * halfPow (c + 1)) :=
        Finset.sum_le_sum fun a _ => deficit_le r (s a) c
      _ = (Q.card : ℝ) * c + (2 : ℝ)^r * (∑ a ∈ Q, halfPow (s a)) *
          halfPow (c + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        simp
      _ ≤ (Q.card : ℝ) * c + (2 : ℝ)^r * (2 : ℝ)^(i + 1) * halfPow (c + 1) := by
        gcongr
        exact (halfPow_pos _).le
      _ ≤ (Q.card : ℝ) * ((c : ℝ) + ((2 : ℝ)^(i + 1) * halfPow (c + 1)) / 4) := by
        have h := mul_le_mul_of_nonneg_right (show (2 : ℝ)^r ≤ (Q.card : ℝ) / 4 by linarith)
          (show 0 ≤ (2 : ℝ)^(i + 1) * halfPow (c + 1) by positivity [halfPow_pos (c + 1)])
        linarith
  cases i with
  | zero =>
      have h := hbound 0
      norm_num [halfPow, defectCap] at h ⊢
      exact h
  | succ i =>
      cases i with
      | zero =>
          have h := hbound 0
          norm_num [halfPow, defectCap] at h ⊢
          exact h
      | succ i =>
          have hprod : (2 : ℝ)^(i + 2 + 1) * halfPow (i + 1) / 4 = 1 := by
            rw [show i + 2 + 1 = (i + 1) + 2 by omega, pow_add]
            have hh := halfPow_mul_two_pow (i + 1)
            nlinarith
          simpa only [defectCap, hprod] using hbound i

private theorem sum_weighted_tail (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * halfPow (i + 3)) =
      1 / 2 - ((n : ℝ) + 2) * halfPow (n + 2) := by
  induction n with
  | zero => norm_num [halfPow]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change 1 / 2 - ((n : ℝ) + 2) * halfPow (n + 2) +
          ((n : ℝ) + 1) * halfPow ((n + 2) + 1) =
        1 / 2 - ((n + 1 : ℕ) + (2 : ℝ)) * halfPow ((n + 2) + 1)
      rw [halfPow_succ (n + 2)]
      push_cast
      ring

theorem weighted_defectCap_le (J : ℕ) :
    (∑ i ∈ Finset.range J, halfPow (i + 1) * defectCap i) ≤ 3 / 4 := by
  cases J with
  | zero => norm_num
  | succ J =>
      cases J with
      | zero => norm_num [defectCap, halfPow]
      | succ n =>
          rw [show n + 1 + 1 = 2 + n by omega, Finset.sum_range_add]
          have hfirst : (∑ i ∈ Finset.range 2, halfPow (i + 1) * defectCap i) = 1 / 4 := by
            norm_num [Finset.sum_range_succ, defectCap, halfPow]
          have hsecond : (∑ i ∈ Finset.range n, halfPow (2 + i + 1) * defectCap (2 + i)) =
              ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * halfPow (i + 3) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [show 2 + i = i + 2 by omega, defectCap, mul_comm]
          rw [hfirst, hsecond, sum_weighted_tail]
          have hnon : 0 ≤ ((n : ℝ) + 2) * halfPow (n + 2) := by positivity [halfPow_pos (n + 2)]
          linarith

theorem padded_tail_le (r : ℕ) : (r : ℝ) * halfPow (r + 3) ≤ 1 / 8 := by
  have hr : (r : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have h := mul_le_mul_of_nonneg_right hr (halfPow_pos (r + 3)).le
  refine h.trans ?_
  unfold halfPow
  rw [pow_add]
  have hh := halfPow_mul_two_pow r
  unfold halfPow at hh
  calc
    (2 : ℝ)^r * ((1 / 2 : ℝ)^r * (1 / 2 : ℝ)^3) =
      ((1 / 2 : ℝ)^r * (2 : ℝ)^r) * (1 / 2 : ℝ)^3 := by ring
    _ ≤ _ := by norm_num [hh]

private theorem single_layer_le (y : ℝ) (hy : y ≤ 1) (J : ℕ) :
    y ≤ halfPow J +
      ∑ i ∈ Finset.range J, halfPow (i + 1) * if halfPow (i + 1) < y then 1 else 0 := by
  induction J with
  | zero => simpa [halfPow] using hy
  | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases h : halfPow (n + 1) < y
      · rw [ite_eq_left h, mul_one, halfPow_succ n]
        linarith
      · rw [ite_eq_right h, mul_zero, add_zero]
        apply (le_of_not_gt h).trans
        apply le_add_of_nonneg_right
        apply Finset.sum_nonneg
        intro i _
        apply mul_nonneg (halfPow_pos _).le
        split <;> norm_num

private theorem layer_weight_sum (J : ℕ) :
    halfPow J + ∑ i ∈ Finset.range J, halfPow (i + 1) = 1 := by
  induction J with
  | zero => norm_num [halfPow]
  | succ n ih =>
      rw [Finset.sum_range_succ, halfPow_succ n]
      linarith

/-- A finite dyadic layer estimate. Padding to r slots is represented by
one unit of cost per missing element. -/
theorem padded_cost_le {α : Type*} (S : Finset α) (cost : α → ℝ) (r J : ℕ)
    (hS : S.card ≤ r) (hc : ∀ x ∈ S, cost x ≤ 1) :
    (∑ x ∈ S, cost x) + ((r - S.card : ℕ) : ℝ) ≤
      (r : ℝ) * halfPow J +
      ∑ i ∈ Finset.range J, halfPow (i + 1) *
        ((r - (S.filter (fun x => cost x ≤ halfPow (i + 1))).card : ℕ) : ℝ) := by
  classical
  let E (i : ℕ) := S.filter (fun x => cost x ≤ halfPow (i + 1))
  let A (i : ℕ) := S.filter (fun x => halfPow (i + 1) < cost x)
  have hcount (i : ℕ) : (E i).card + (A i).card = S.card := by
    simpa only [E, A, not_le] using
      (Finset.card_filter_add_card_filter_not (s := S) (fun x => cost x ≤ halfPow (i + 1)))
  have hcast (i : ℕ) : ((r - (E i).card : ℕ) : ℝ) =
      ((r - S.card : ℕ) : ℝ) + ((A i).card : ℝ) := by
    have hh := hcount i
    exact_mod_cast (show r - (E i).card = r - S.card + (A i).card by omega)
  have hinder (i : ℕ) :
      (∑ x ∈ S, halfPow (i + 1) * if halfPow (i + 1) < cost x then 1 else 0) =
        halfPow (i + 1) * ((A i).card : ℝ) := by
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    simp [A]
  let p : ℝ := ((r - S.card : ℕ) : ℝ)
  have hp : p = p * halfPow J + ∑ i ∈ Finset.range J, halfPow (i + 1) * p := by
    simp_rw [mul_comm (halfPow _) p]
    rw [← Finset.mul_sum, ← mul_add, layer_weight_sum J, mul_one]
  have hs : (∑ x ∈ S, cost x) ≤
      (S.card : ℝ) * halfPow J + ∑ i ∈ Finset.range J, halfPow (i + 1) * ((A i).card : ℝ) := by
    have h := Finset.sum_le_sum (fun x hx => single_layer_le (cost x) (hc x hx) J)
    rw [Finset.sum_add_distrib, Finset.sum_comm] at h
    simp_rw [hinder] at h
    simpa using h
  have hscard : (S.card : ℝ) + p = (r : ℝ) := by
    dsimp [p]
    exact_mod_cast (show S.card + (r - S.card) = r by omega)
  change (∑ x ∈ S, cost x) + p ≤
    (r : ℝ) * halfPow J + ∑ i ∈ Finset.range J, halfPow (i + 1) * ((r - (E i).card : ℕ) : ℝ)
  simp_rw [hcast, ← show p = ((r - S.card : ℕ) : ℝ) from rfl, mul_add, Finset.sum_add_distrib]
  rw [← hscard, add_mul]
  linarith

end Erdos963.SingleBlock
