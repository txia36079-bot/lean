import Erdos963.CircleGeometry
import Erdos963.CircleHeight
import Erdos963.CircleSecondMoment

open scoped BigOperators
open MeasureTheory Set

namespace Erdos963

private theorem real_volume_pi_arcs (A : Fin 3 → Set UnitAddCircle) :
    (volume : Measure (Fin 3 → UnitAddCircle)).real (Set.pi univ A) =
      ∏ j, (volume : Measure UnitAddCircle).real (A j) := by
  simp only [Measure.real, volume_pi_pi, ENNReal.toReal_prod]

private theorem covariance_le_of_joint_products (p : Fin 3 → ℝ) {r δ : ℝ}
    (hp : ∀ j, 0 < p j) (hcomp : ∀ j k, p j ≤ 2 * p k)
    (hr : 0 < r) (hrp : r ^ 3 = ∏ j, p j) (hδ : 0 ≤ δ) :
    (∏ j, p j * (p j + δ)) - (∏ j, p j) ^ 2 ≤
      6 * r ^ 5 * δ + 12 * r ^ 4 * δ ^ 2 + 8 * r ^ 3 * δ ^ 3 := by
  have hrj (j : Fin 3) : r ≤ 2 * p j := by
    apply (pow_le_pow_iff_left₀ hr.le (mul_nonneg (by norm_num) (hp j).le) (by decide : (3 : ℕ) ≠ 0)).1
    rw [hrp]
    calc
      _ ≤ ∏ _k : Fin 3, 2 * p j := Finset.prod_le_prod₀ (fun k _ => (hp k).le)
        (fun k _ => hcomp k j)
      _ = _ := by simp
  let C := 1 + 2 * δ / r
  have hb (j : Fin 3) : p j * (p j + δ) ≤ (p j) ^ 2 * C := by
    have hδ' : δ ≤ p j * (2 * δ / r) := by
      rw [← mul_div_assoc, le_div_iff₀ hr]
      nlinarith only [mul_le_mul_of_nonneg_right (hrj j) hδ]
    calc
      _ ≤ p j * (p j + p j * (2 * δ / r)) :=
        mul_le_mul_of_nonneg_left (by gcongr) (hp j).le
      _ = _ := by dsimp [C]; ring
  have hprod : (∏ j, p j * (p j + δ)) ≤ r ^ 6 * C ^ 3 := by
    calc
      _ ≤ ∏ j, ((p j) ^ 2 * C) :=
        Finset.prod_le_prod₀ (fun j _ => mul_nonneg (hp j).le
          (add_nonneg (hp j).le hδ)) (fun j _ => hb j)
      _ = r ^ 6 * C ^ 3 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, ← hrp, ← pow_mul]
        simp
  have hpoly : r ^ 6 * C ^ 3 - (r ^ 3) ^ 2 =
      6 * r ^ 5 * δ + 12 * r ^ 4 * δ ^ 2 + 8 * r ^ 3 * δ ^ 3 := by
    dsimp [C]
    field_simp
    ring
  rw [← hrp, ← hpoly]
  exact sub_le_sub_right hprod _

private def threeCircleHit (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ)
    (a : ℕ) : Set (Fin 3 → UnitAddCircle) :=
  {θ | ∀ j, a • θ j ∈ arc (c j) (p j)}

private theorem threeCircleHit_pi (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ)
    (a : ℕ) : threeCircleHit c p a =
      Set.pi univ (fun j => {y : UnitAddCircle | a • y ∈ arc (c j) (p j)}) := by
  ext θ
  simp [threeCircleHit]

/-- Haar volume on the product of three unit circles is a probability measure. -/
theorem circle_product_isProbability :
    IsProbabilityMeasure (volume : Measure (Fin 3 → UnitAddCircle)) := by
  constructor
  have heq : (univ : Set (Fin 3 → UnitAddCircle)) = Set.pi univ (fun _ => univ) := by
    ext θ
    simp
  rw [heq, volume_pi_pi]
  simp

/-- Three-coordinate second moment bound, with the one-coordinate joint
estimate expressed as a hypothesis. -/
theorem circle_hitting_probability_of_joint (S : Finset ℕ) (hS : S.Nonempty)
    (hpos : ∀ a ∈ S, 0 < a) (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ)
    (hp : ∀ j, 0 < p j) (hp₁ : ∀ j, p j ≤ 1) (hcomp : ∀ j k, p j ≤ 2 * p k)
    (hjoint : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ j,
      (volume : Measure UnitAddCircle).real
          {x | a • x ∈ arc (c j) (p j) ∧ b • x ∈ arc (c j) (p j)} ≤
        p j * (p j + 1 / (circleHeight a b : ℝ))) :
    (volume : Measure (Fin 3 → UnitAddCircle)).real
        {θ | ∀ a ∈ S, ¬ ∀ j, a • θ j ∈ arc (c j) (p j)} ≤
      64 / Real.sqrt ((S.card : ℝ) * ∏ j, p j) := by
  classical
  let μ : Measure (Fin 3 → UnitAddCircle) := volume
  have hμ : IsProbabilityMeasure μ := circle_product_isProbability
  let E := threeCircleHit c p
  let P : ℝ := ∏ j, p j
  let N : ℝ := S.card
  let x : ℝ := Real.sqrt (N * P)
  have hP : 0 < P := Finset.prod_pos (fun j _ => hp j)
  have hP₁ : P ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (hp j).le) (fun j _ => hp₁ j)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hS.card_pos
  have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hx₂ : x ^ 2 = N * P := Real.sq_sqrt (by positivity)
  change μ.real {θ | ∀ a ∈ S, θ ∉ E a} ≤ 64 / x
  by_cases hlarge : 1 ≤ N * P
  swap
  · have hx₁ : x ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge hlarge))
    exact measureReal_le_one.trans ((le_div_iff₀ hx).2 (by linarith))
  have hE (a : ℕ) : MeasurableSet (E a) := by
    rw [show E = threeCircleHit c p by rfl, threeCircleHit_pi]
    exact MeasurableSet.univ_pi (fun j => measurableSet_arc_hit a (c j) (p j))
  have hEm (a : ℕ) (ha : a ∈ S) : μ.real (E a) = P := by
    rw [show μ = volume by rfl, show E = threeCircleHit c p by rfl, threeCircleHit_pi,
      real_volume_pi_arcs]
    exact Finset.prod_congr rfl (fun j _ =>
      measure_arc_hit a (hpos a ha) (c j) (hp j).le (hp₁ j))
  have hpairs (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (hab : a ≠ b) :
      μ.real (E a ∩ E b) ≤ ∏ j, p j * (p j + 1 / (circleHeight a b : ℝ)) := by
    have hbox : E a ∩ E b = Set.pi univ (fun j => {y : UnitAddCircle |
        a • y ∈ arc (c j) (p j) ∧ b • y ∈ arc (c j) (p j)}) := by
      ext θ
      simp only [E, threeCircleHit, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi,
        Set.mem_univ, true_implies, forall_and]
    rw [hbox, show μ = volume by rfl, real_volume_pi_arcs]
    exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
      (fun j _ => hjoint a ha b hb hab j)
  let r := P ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hP _
  have hrp : r ^ 3 = P := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    norm_num
  have hr₁ : r ≤ 1 := by
    apply (pow_le_pow_iff_left₀ hr.le zero_le_one (by decide : (3 : ℕ) ≠ 0)).1
    simpa [hrp] using hP₁
  have hcov (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S.erase a) :
      μ.real (E a ∩ E b) - P ^ 2 ≤
        6 * r ^ 5 * (1 / (circleHeight a b : ℝ)) +
        12 * r ^ 4 * (1 / (circleHeight a b : ℝ) ^ 2) +
        8 * r ^ 3 * (1 / (circleHeight a b : ℝ) ^ 3) := by
    have h := covariance_le_of_joint_products p hp hcomp hr hrp
      (δ := 1 / (circleHeight a b : ℝ)) (by positivity)
    simpa [div_pow] using
      ((sub_le_sub_right (hpairs a ha b (Finset.mem_of_mem_erase hb)
        (Finset.mem_erase.mp hb).1.symm) (P ^ 2)).trans h)
  let R := r ^ 3 + 6 * r ^ 5 * (2 * Real.sqrt N) +
    12 * r ^ 4 * (1 + Real.log N) + 8 * r ^ 3 * 3
  have hrow (a : ℕ) (ha : a ∈ S) :
      ∑ b ∈ S, (μ.real (E a ∩ E b) - P ^ 2) ≤ R := by
    obtain ⟨h₁, h₂, h₃⟩ := circleHeight_row_bounds S ha hpos
    have hsum := Finset.sum_le_sum (fun b hb => hcov a ha b hb)
    rw [← Finset.add_sum_erase S (fun b => μ.real (E a ∩ E b) - P ^ 2) ha]
    have hdiag : μ.real (E a ∩ E a) - P ^ 2 ≤ r ^ 3 := by
      rw [Set.inter_self, hEm a ha, hrp]
      exact sub_le_self _ (sq_nonneg _)
    have htail : (∑ b ∈ S.erase a, (μ.real (E a ∩ E b) - P ^ 2)) ≤
        6 * r ^ 5 * (2 * Real.sqrt N) +
        12 * r ^ 4 * (1 + Real.log N) + 8 * r ^ 3 * 3 := by
      refine hsum.trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      gcongr
    dsimp [R]
    linarith
  have hrows : (∑ a ∈ S, ∑ b ∈ S, (μ.real (E a ∩ E b) - P ^ 2)) ≤ N * R := by
    calc
      _ ≤ ∑ _a ∈ S, R := Finset.sum_le_sum hrow
      _ = _ := by simp [N]
  have hdiff : (∑ a ∈ S, ∑ b ∈ S, (μ.real (E a ∩ E b) - P ^ 2)) =
      (∑ a ∈ S, ∑ b ∈ S, μ.real (E a ∩ E b)) - (N * P) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, N]
    ring
  have h := (noHit_mul_sq_le_secondMoment (μ := μ) S E (fun a _ => hE a) P hEm).trans
    (hdiff ▸ hrows)
  have hbudget : N * R ≤ 64 * x ^ 3 := by
    have hm : 1 ≤ N * r ^ 3 := by rwa [hrp]
    have hb := circle_covariance_budget hN hr hr₁ hm
    simpa only [R, hrp, x] using hb
  have hone : μ.real {θ | ∀ a ∈ S, θ ∉ E a} * (N * P) ^ 2 ≤ 64 * x ^ 3 :=
    h.trans hbudget
  apply (le_div_iff₀ hx).2
  apply (mul_le_mul_iff_left₀ (show 0 < x ^ 3 by positivity)).1
  rw [show μ.real {θ | ∀ a ∈ S, θ ∉ E a} * x * x ^ 3 =
      μ.real {θ | ∀ a ∈ S, θ ∉ E a} * (N * P) ^ 2 by rw [← hx₂]; ring]
  exact hone

/-- **Manuscript Lemma 3.2.** On the product of three uniform circles, the
probability of missing all frequencies is at most `64 / sqrt (N * p)`. -/
theorem circle_hitting_probability (S : Finset ℕ) (hS : S.Nonempty)
    (hpos : ∀ a ∈ S, 0 < a) (c : Fin 3 → UnitAddCircle) (p : Fin 3 → ℝ)
    (hp : ∀ j, 0 < p j) (hp₁ : ∀ j, p j ≤ 1) (hcomp : ∀ j k, p j ≤ 2 * p k) :
    (volume : Measure (Fin 3 → UnitAddCircle)).real
        {θ | ∀ a ∈ S, ¬ ∀ j, a • θ j ∈ arc (c j) (p j)} ≤
      64 / Real.sqrt ((S.card : ℝ) * ∏ j, p j) := by
  apply circle_hitting_probability_of_joint S hS hpos c p hp hp₁ hcomp
  intro a ha b hb _ j
  exact measure_joint_hit_le a b (hpos a ha) (hpos b hb) (c j) (hp j).le (hp₁ j)

end Erdos963
