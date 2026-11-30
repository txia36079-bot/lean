import Mathlib

open scoped BigOperators

namespace Erdos963

/-- A grid index on the closed unit interval. The last cell includes the right endpoint. -/
noncomputable def gridIndex (T : ℕ) (hT : 0 < T) (x : ℝ) : Fin T :=
  ⟨min ⌊(T : ℝ) * x⌋₊ (T - 1), lt_of_le_of_lt (min_le_right ..) (by omega)⟩

theorem gridIndex_bounds {T : ℕ} (hT : 0 < T) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ((gridIndex T hT x).val : ℝ) ≤ (T : ℝ) * x ∧
      (T : ℝ) * x ≤ ((gridIndex T hT x).val : ℝ) + 1 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hn := mul_nonneg hT'.le hx.1
  constructor
  · have h := Nat.floor_le hn
    refine le_trans ?_ h
    exact_mod_cast min_le_left ⌊(T : ℝ) * x⌋₊ (T - 1)
  · by_cases hfloor : ⌊(T : ℝ) * x⌋₊ ≤ T - 1
    · have h := Nat.lt_floor_add_one ((T : ℝ) * x)
      simpa [gridIndex, min_eq_left hfloor] using h.le
    · have hcast : ((T - 1 : ℕ) : ℝ) + 1 = T := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have h := mul_le_mul_of_nonneg_left hx.2 hT'.le
      simpa [gridIndex, min_eq_right (le_of_not_ge hfloor), hcast] using h

theorem abs_sub_le_inv_of_gridIndex_eq {T : ℕ} (hT : 0 < T) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (heq : gridIndex T hT x = gridIndex T hT y) :
    |x - y| ≤ 1 / (T : ℝ) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hh := gridIndex_bounds hT hx
  rw [heq] at hh
  have hh' := gridIndex_bounds hT hy
  have h : |(T : ℝ) * x - (T : ℝ) * y| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [hh.1, hh.2, hh'.1, hh'.2]
  rw [← mul_sub, abs_mul, abs_of_pos hT'] at h
  exact (le_div_iff₀ hT').mpr (by simpa [mul_comm] using h)

/-- Pigeonhole on a finite partition in the weighted form used to pick a common prime. -/
theorem exists_weighted_column {X Y : Type*} (rows : Finset X) (columns : Finset Y)
    (hcolumns : columns.Nonempty) (weight : X → ℕ) (good : X → Y → Prop)
    [DecidableRel good] {d : ℕ}
    (hrow : ∀ x ∈ rows, columns.card ≤ d * (columns.filter (good x)).card) :
    ∃ y ∈ columns, (∑ x ∈ rows, weight x) ≤ d * (∑ x ∈ rows.filter (good · y), weight x) := by
  classical
  let a : X → Y → ℕ := fun x y => if good x y then weight x else 0
  have ha (x : X) : (∑ y ∈ columns, a x y) = (columns.filter (good x)).card * weight x := by
    simp [a, ← Finset.sum_filter]
  have hb (y : Y) : (∑ x ∈ rows, a x y) = ∑ x ∈ rows.filter (good · y), weight x := by
    simp [a, ← Finset.sum_filter]
  have hx := Finset.sum_le_sum (s := rows)
    (fun x hx => Nat.mul_le_mul_right (weight x) (hrow x hx))
  simp_rw [mul_assoc, ← ha, ← Finset.mul_sum] at hx
  rw [Finset.sum_comm] at hx
  simp_rw [hb] at hx
  by_contra! h
  have hz := Finset.sum_lt_sum_of_nonempty hcolumns (fun y hy => h y hy)
  rw [← Finset.mul_sum] at hz
  simp only [Finset.sum_const, nsmul_eq_mul] at hz
  exact (not_lt_of_ge hx) hz

end Erdos963
