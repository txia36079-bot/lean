import Mathlib

open scoped BigOperators

namespace Erdos963

/-- Height of the reduced ratio of two natural-number frequencies. -/
def circleHeight (a b : ℕ) : ℕ := max a b / Nat.gcd a b

theorem circleHeight_pos {a b : ℕ} (ha : 0 < a) : 0 < circleHeight a b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hle := (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)).trans (le_max_left a b)
  exact Nat.div_pos hle hg

private def ratioPair (a b : ℕ) : ℕ × ℕ :=
  (a / Nat.gcd a b, b / Nat.gcd a b)

private theorem ratioPair_injective {a : ℕ} (ha : 0 < a) :
    Function.Injective (ratioPair a) := by
  intro b c h
  have hfirst : a / Nat.gcd a b = a / Nat.gcd a c := congrArg Prod.fst h
  have hsecond : b / Nat.gcd a b = c / Nat.gcd a c := congrArg Prod.snd h
  have hbg : a / Nat.gcd a b * Nat.gcd a b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hcg : a / Nat.gcd a c * Nat.gcd a c = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
  have hp : 0 < a / Nat.gcd a b :=
    Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left b ha)
  have hg : Nat.gcd a b = Nat.gcd a c := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [hbg, hfirst, hcg]
  calc
    b = b / Nat.gcd a b * Nat.gcd a b := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
    _ = c / Nat.gcd a c * Nat.gcd a c := by rw [hsecond, hg]
    _ = c := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)

/-- For a fixed positive frequency, at most `K^2` positive frequencies can
have reduced ratio of height at most `K`. -/
private theorem card_height_le (S : Finset ℕ) {a K : ℕ} (ha : 0 < a)
    (hS : ∀ b ∈ S, 0 < b) :
    (S.filter (fun b => circleHeight a b ≤ K)).card ≤ K ^ 2 := by
  let A := S.filter (fun b => circleHeight a b ≤ K)
  rw [← Finset.card_image_of_injective A (ratioPair_injective ha)]
  have hsub : A.image (ratioPair a) ⊆ (Finset.Icc 1 K).product (Finset.Icc 1 K) := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hbS, hbk⟩ := Finset.mem_filter.mp hb
    have hg := Nat.gcd_pos_of_pos_left b ha
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
    · exact (Nat.div_le_div_right (le_max_left a b)).trans hbk
    · exact Nat.div_pos (Nat.le_of_dvd (hS b hbS) (Nat.gcd_dvd_right a b)) hg
    · exact (Nat.div_le_div_right (le_max_right a b)).trans hbk
  simpa [Finset.card_product, Nat.card_Icc, pow_two] using Finset.card_le_card hsub

/-- Ordering the reduced heights, including possible repeated heights, puts
the height at rank `i` above the square root of `i+1`. -/
private theorem exists_height_order (S : Finset ℕ) {a : ℕ} (ha : 0 < a)
    (hS : ∀ b ∈ S, 0 < b) :
    ∃ E : Fin S.card ≃ S, ∀ i : Fin S.card,
      i.val + 1 ≤ (circleHeight a (E i).val) ^ 2 := by
  classical
  let f : ℕ → Lex (ℕ × ℕ) := fun b => toLex (circleHeight a b, b)
  have hf : Function.Injective f := fun _ _ h => congrArg (fun x => (ofLex x).2) h
  let A := S.image f
  have hcard : A.card = S.card := Finset.card_image_of_injective _ hf
  let G : Fin S.card ≃o A := A.orderIsoOfFin hcard
  let map : S → A := fun b => ⟨f b.val, Finset.mem_image_of_mem f b.property⟩
  have hmap : Function.Bijective map := by
    constructor
    · intro b c h
      exact Subtype.ext (hf (congrArg Subtype.val h))
    · intro x
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp x.property
      exact ⟨⟨b, hb⟩, Subtype.ext heq⟩
  let F : S ≃ A := Equiv.ofBijective map hmap
  let E : Fin S.card ≃ S := G.toEquiv.trans F.symm
  have heq (i : Fin S.card) : f (E i).val = (G i).val := by
    exact congrArg Subtype.val (F.apply_symm_apply (G i))
  have hle {i j : Fin S.card} (hij : i ≤ j) :
      circleHeight a (E i).val ≤ circleHeight a (E j).val := by
    have h : f (E i).val ≤ f (E j).val := by
      rw [heq, heq]
      exact G.monotone hij
    rcases Prod.Lex.toLex_le_toLex.mp h with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨E, fun i => ?_⟩
  let V := S.filter (fun b => circleHeight a b ≤ circleHeight a (E i).val)
  let g : Fin S.card → ℕ := fun j => (E j).val
  have hsubset : (Finset.Iic i).image g ⊆ V := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨(E j).property, hle (Finset.mem_Iic.mp hj)⟩
  have hg : Function.Injective g := fun _ _ h => E.injective (Subtype.ext h)
  have hh := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hg, Fin.card_Iic] at hh
  exact hh.trans (card_height_le S ha hS)

private theorem sum_inv_sqrt_le (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have ha := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hb := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hstep : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    linarith

private theorem sum_inv_linear_le (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  have aux (m : ℕ) :
      ∑ i ∈ Finset.range (m + 1), 1 / ((i : ℝ) + 1) ≤ 1 + Real.log ((m : ℝ) + 1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have hx : 0 < (m : ℝ) + 1 := by positivity
      have hy : 0 < (m : ℝ) + 1 + 1 := by positivity
      have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
      rw [Real.log_div hx.ne' hy.ne'] at hh
      have hq : ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) - 1 =
          -(1 / ((m : ℝ) + 1 + 1)) := by field_simp; ring
      rw [hq] at hh
      linarith
  rcases n with _ | n
  · norm_num
  · refine (aux n).trans ?_
    gcongr
    linarith

private theorem sum_inv_sqrt_cube_le (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (Real.sqrt ((i : ℝ) + 1)) ^ 3 ≤ 3 := by
  have aux (m : ℕ) :
      ∑ i ∈ Finset.range (m + 1), 1 / (Real.sqrt ((i : ℝ) + 1)) ^ 3 ≤
        3 - 2 / Real.sqrt ((m : ℝ) + 1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast
      let a := Real.sqrt ((m : ℝ) + 1)
      let b := Real.sqrt ((m : ℝ) + 1 + 1)
      have ha : 0 < a := by dsimp [a]; positivity
      have hb : 0 < b := by dsimp [b]; positivity
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have ha₂ : a ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hb₂ : b ^ 2 = (m : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
      have hf : (b - a) * (b + a) = 1 := by nlinarith
      have hg : a * (b + a) ≤ 2 * b ^ 2 := by
        have hh := mul_le_mul hab (show b + a ≤ 2 * b by linarith) (by linarith) hb.le
        nlinarith
      have hj := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hab)
      have hstep : 1 / b ^ 3 ≤ 2 / a - 2 / b := by
        have hk : a ≤ 2 * b ^ 2 * (b - a) := by
          calc
            a = (b - a) * (a * (b + a)) := by linear_combination -a * hf
            _ ≤ (b - a) * (2 * b ^ 2) := hj
            _ = _ := by ring
        have hdiv : 2 / a - 2 / b = 2 * (b - a) / (a * b) := by
          field_simp
        rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
        have hkb := mul_le_mul_of_nonneg_right hk hb.le
        nlinarith
      change _ + 1 / b ^ 3 ≤ 3 - 2 / b
      change _ ≤ 3 - 2 / a at ih
      linarith
  rcases n with _ | n
  · norm_num
  · exact (aux n).trans (sub_le_self _ (by positivity))

/-- The inverse-height row bounds needed by the three-dimensional second moment. -/
theorem circleHeight_row_bounds (S : Finset ℕ) {a : ℕ} (ha : a ∈ S)
    (hS : ∀ b ∈ S, 0 < b) :
    (∑ b ∈ S.erase a, 1 / (circleHeight a b : ℝ)) ≤ 2 * Real.sqrt S.card ∧
    (∑ b ∈ S.erase a, 1 / (circleHeight a b : ℝ) ^ 2) ≤ 1 + Real.log S.card ∧
    (∑ b ∈ S.erase a, 1 / (circleHeight a b : ℝ) ^ 3) ≤ 3 := by
  classical
  let R := S.erase a
  have hR : ∀ b ∈ R, 0 < b := fun b hb => hS b (Finset.mem_of_mem_erase hb)
  obtain ⟨E, hE⟩ := exists_height_order R (hS a ha) hR
  have hcut (i : Fin R.card) : Real.sqrt ((i : ℝ) + 1) ≤
      (circleHeight a (E i).val : ℝ) := by
    have h := hE i
    have hh : (i : ℝ) + 1 ≤ (circleHeight a (E i).val : ℝ) ^ 2 := by exact_mod_cast h
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
    exact hh
  have hcard : R.card + 1 = S.card := by
    simp only [R, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hsum (k : ℕ) :
      (∑ b ∈ R, 1 / (circleHeight a b : ℝ) ^ k) ≤
        ∑ i ∈ Finset.range R.card, 1 / (Real.sqrt ((i : ℝ) + 1)) ^ k := by
    rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp E,
      ← Fin.sum_univ_eq_sum_range (fun i => 1 / (Real.sqrt ((i : ℝ) + 1)) ^ k)]
    apply Finset.sum_le_sum
    intro i _
    have hs : 0 < Real.sqrt ((i : ℝ) + 1) := by positivity
    gcongr
    exact hcut i
  refine ⟨?_, ?_, (hsum 3).trans (sum_inv_sqrt_cube_le _)⟩
  · simpa [R, pow_one] using
      ((hsum 1).trans (by simp only [pow_one]; exact sum_inv_sqrt_le _)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (show R.card ≤ S.card by omega)))
          (by norm_num))
  · refine (hsum 2).trans ?_
    have hSq (i : ℕ) : Real.sqrt ((i : ℝ) + 1) ^ 2 = (i : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    simp_rw [hSq]
    have h := sum_inv_linear_le R.card
    rwa [← Nat.cast_add_one, hcard] at h

end Erdos963
