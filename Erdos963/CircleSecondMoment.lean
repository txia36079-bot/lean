import Mathlib

open scoped BigOperators
open MeasureTheory Set

namespace Erdos963

private noncomputable def eventIndicator {Ω : Type*} (E : Set Ω) : Ω → ℝ :=
  E.indicator 1

private theorem integrable_eventIndicator {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E) :
    Integrable (eventIndicator E) μ :=
  (integrable_const (1 : ℝ)).indicator hE

private theorem eventIndicator_mul {Ω : Type*} (E F : Set Ω) (x : Ω) :
    eventIndicator E x * eventIndicator F x = eventIndicator (E ∩ F) x := by
  classical
  by_cases hx : x ∈ E <;> by_cases hy : x ∈ F <;>
    simp [eventIndicator, hx, hy]

/-- The unnormalized second-moment estimate for the event that no member of a
finite family is hit. -/
theorem noHit_mul_sq_le_secondMoment {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Finset ι) (E : ι → Set Ω)
    (hE : ∀ a ∈ S, MeasurableSet (E a)) (p : ℝ)
    (hmarginal : ∀ a ∈ S, μ.real (E a) = p) :
    μ.real {x | ∀ a ∈ S, x ∉ E a} * ((S.card : ℝ) * p) ^ 2 ≤
      ∑ a ∈ S, ∑ b ∈ S, μ.real (E a ∩ E b) - ((S.card : ℝ) * p) ^ 2 := by
  classical
  let F : Set Ω := {x | ∀ a ∈ S, x ∉ E a}
  have hF : MeasurableSet F := by
    have heq : F = (⋃ a ∈ S, E a)ᶜ := by ext x; simp [F]
    rw [heq]
    exact (S.measurableSet_biUnion hE).compl
  let X : Ω → ℝ := fun x => ∑ a ∈ S, eventIndicator (E a) x
  let m : ℝ := (S.card : ℝ) * p
  have hXi : Integrable X μ :=
    integrable_finsetSum S fun a ha => integrable_eventIndicator (hE a ha)
  have hXmean : ∫ x, X x ∂μ = m := by
    unfold X
    rw [integral_finsetSum S (fun a ha => integrable_eventIndicator (hE a ha))]
    calc
      _ = ∑ a ∈ S, μ.real (E a) :=
        Finset.sum_congr rfl fun a ha => integral_indicator_one (hE a ha)
      _ = ∑ _a ∈ S, p := Finset.sum_congr rfl hmarginal
      _ = _ := by simp [m]
  have hsq : (fun x => X x ^ 2) =
      fun x => ∑ a ∈ S, ∑ b ∈ S, eventIndicator (E a ∩ E b) x := by
    funext x
    simp only [X, pow_two, Finset.sum_mul_sum, eventIndicator_mul]
  have hsq_i {a} (ha : a ∈ S) : Integrable (fun x => ∑ b ∈ S, eventIndicator (E a ∩ E b) x) μ :=
    integrable_finsetSum S fun b hb => integrable_eventIndicator ((hE a ha).inter (hE b hb))
  have hXsqi : Integrable (fun x => X x ^ 2) μ := by
    rw [hsq]
    exact integrable_finsetSum _ fun _ ha => hsq_i ha
  have hXsq : ∫ x, X x ^ 2 ∂μ = ∑ a ∈ S, ∑ b ∈ S, μ.real (E a ∩ E b) := by
    change (∫ x, (fun z => X z ^ 2) x ∂μ) = _
    rw [hsq, integral_finsetSum S (fun a ha => hsq_i ha)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum S (fun b hb => integrable_eventIndicator ((hE a ha).inter (hE b hb)))]
    exact Finset.sum_congr rfl fun b hb => integral_indicator_one ((hE a ha).inter (hE b hb))
  have hXi' : Integrable (fun x => 2 * m * X x) μ := hXi.const_mul _
  have hvar : (fun x => (X x - m) ^ 2) = fun x => X x ^ 2 - 2 * m * X x + m ^ 2 := by
    funext x
    ring
  have hV : ∫ x, (X x - m) ^ 2 ∂μ = (∑ a ∈ S, ∑ b ∈ S, μ.real (E a ∩ E b)) - m ^ 2 := by
    change (∫ x, (fun z => (X z - m) ^ 2) x ∂μ) = _
    have hsub : Integrable (fun x => X x ^ 2 - 2 * m * X x) μ := hXsqi.sub hXi'
    have hconst : Integrable (fun _ : Ω => m ^ 2) μ := integrable_const _
    rw [hvar, integral_add hsub hconst,
      integral_sub hXsqi hXi', integral_const_mul, hXsq, hXmean]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hi : Integrable (fun x => eventIndicator F x * m ^ 2) μ :=
    (integrable_eventIndicator hF).mul_const _
  have hv : Integrable (fun x => (X x - m) ^ 2) μ := by
    rw [hvar]
    exact (hXsqi.sub hXi').add (integrable_const _)
  have hpoint (x : Ω) : eventIndicator F x * m ^ 2 ≤ (X x - m) ^ 2 := by
    by_cases hx : x ∈ F
    · have hzero : X x = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        exact indicator_of_notMem (hx a ha) _
      simp [eventIndicator, hx, hzero]
    · simpa [eventIndicator, hx] using sq_nonneg (X x - m)
  have hbound := integral_mono hi hv hpoint
  rw [hV, integral_mul_const, show (∫ x, eventIndicator F x ∂μ) = μ.real F from
    integral_indicator_one hF] at hbound
  exact hbound

private theorem one_add_log_le_twice_cuberoot {n : ℝ} (hn : 0 < n) :
    1 + Real.log n ≤ 2 * n ^ (1 / 3 : ℝ) := by
  let r := n ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hn _
  have hlog : Real.log n = 3 * Real.log r := by
    dsimp [r]
    rw [Real.log_rpow hn]
    ring
  have h := Real.log_le_sub_one_of_pos (show 0 < r / (3 / 2 : ℝ) by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0 < (3 / 2 : ℝ) by norm_num)
  rw [Real.log_div hr.ne' (by norm_num : (3 / 2 : ℝ) ≠ 0)] at h
  change 1 + Real.log n ≤ 2 * r
  linarith

/-- Numerical bound for the three covariance terms and the diagonal term. -/
theorem circle_covariance_budget {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hm : 1 ≤ n * r ^ 3) :
    n * (r ^ 3 + 6 * r ^ 5 * (2 * Real.sqrt n) +
      12 * r ^ 4 * (1 + Real.log n) + 8 * r ^ 3 * 3) ≤
      64 * Real.sqrt (n * r ^ 3) ^ 3 := by
  let x := Real.sqrt (n * r ^ 3)
  have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hx₂ : x ^ 2 = n * r ^ 3 := Real.sq_sqrt (by positivity)
  have hx₁ : 1 ≤ x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hm
  have hlin : r ^ 2 * Real.sqrt n ≤ x := by
    apply (sq_le_sq₀ (by positivity) hx.le).mp
    rw [mul_pow, Real.sq_sqrt hn.le, hx₂]
    have hpow : r ^ 4 ≤ r ^ 3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hr₁
    nlinarith
  let t := n ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hn _
  have ht₃ : t ^ 3 = n := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num
  have hrt₃ : (r * t) ^ 3 = n * r ^ 3 := by rw [mul_pow, ht₃, mul_comm]
  have hrt₁ : 1 ≤ r * t := by
    have h := (pow_le_pow_iff_left₀ (show 0 ≤ (1 : ℝ) by norm_num) (show 0 ≤ r * t by positivity)
      (show (3 : ℕ) ≠ 0 by norm_num))
    apply h.mp
    simpa [hrt₃] using hm
  have hrt : r * t ≤ x := by
    apply (sq_le_sq₀ (by positivity) hx.le).mp
    rw [hx₂, ← hrt₃, pow_succ]
    exact le_mul_of_one_le_right (by positivity) hrt₁
  have hhar : r * (1 + Real.log n) ≤ 2 * x := by
    have h : 1 + Real.log n ≤ 2 * t := one_add_log_le_twice_cuberoot hn
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  change n * (r ^ 3 + 6 * r ^ 5 * (2 * Real.sqrt n) +
      12 * r ^ 4 * (1 + Real.log n) + 8 * r ^ 3 * 3) ≤ 64 * x ^ 3
  have hA := mul_le_mul_of_nonneg_left hx₁ (show 0 ≤ n * r ^ 3 by positivity)
  have hB := mul_le_mul_of_nonneg_left hlin (show 0 ≤ n * r ^ 3 by positivity)
  have hC := mul_le_mul_of_nonneg_left hhar (show 0 ≤ n * r ^ 3 by positivity)
  have hD : x ^ 3 = n * r ^ 3 * x := by rw [pow_succ, hx₂]
  nlinarith only [hA, hB, hC, hD, show 0 ≤ n * r ^ 3 * x by positivity]

end Erdos963
