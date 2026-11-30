import Erdos963.Boxes
import Erdos963.MarkedProjection

open scoped BigOperators

namespace Erdos963

/-- The three-dimensional fine grid, with its first coordinate represented by
an integer interval and the two remaining coordinates by real unit intervals. -/
abbrev FineIndex (T : ℕ) := Fin T × (Fin T × Fin T)

instance (T : ℕ) : Fintype (FineIndex T) := inferInstanceAs (Fintype (Fin T × (Fin T × Fin T)))
instance (T : ℕ) : DecidableEq (FineIndex T) :=
  inferInstanceAs (DecidableEq (Fin T × (Fin T × Fin T)))

noncomputable def fineKey {m T B : ℕ} (hT : 0 < T) (hB : 0 < B)
    (hm : m ≤ T * B) (ρ w : ℕ → ℝ) (z : Fin m) : FineIndex T :=
  (⟨z.val / B, (Nat.div_lt_iff_lt_mul hB).mpr (z.isLt.trans_le hm)⟩,
    gridIndex T hT (ρ z), gridIndex T hT (w z))

noncomputable def fineMembers {m T B : ℕ} (hT : 0 < T) (hB : 0 < B)
    (hm : m ≤ T * B) (S : Finset (Fin m)) (ρ w : ℕ → ℝ) (c : FineIndex T) :
    Finset (Fin B) :=
  (S.filter (fun z => fineKey hT hB hm ρ w z = c)).image
    (fun z => ⟨z.val % B, Nat.mod_lt _ hB⟩)

theorem mem_fineMembers_iff {m T B : ℕ} (hT : 0 < T) (hB : 0 < B)
    (hm : m ≤ T * B) (S : Finset (Fin m)) (ρ w : ℕ → ℝ) (c : FineIndex T)
    (i : Fin B) :
    i ∈ fineMembers hT hB hm S ρ w c ↔
      ∃ z ∈ S, fineKey hT hB hm ρ w z = c ∧ z.val = c.1.val * B + i.val := by
  classical
  simp only [fineMembers, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hkey⟩, hi⟩
    refine ⟨z, hz, hkey, ?_⟩
    have hdiv : z.val / B = c.1.val := congrArg (fun a : FineIndex T => a.1.val) hkey
    have hmod : z.val % B = i.val := congrArg Fin.val hi
    have h := Nat.mod_add_div z.val B
    simpa [hdiv, hmod, Nat.mul_comm, Nat.add_comm] using h.symm
  · rintro ⟨z, hz, hkey, hi⟩
    refine ⟨z, ⟨hz, hkey⟩, Fin.ext ?_⟩
    have hdiv : z.val / B = c.1.val := congrArg (fun a : FineIndex T => a.1.val) hkey
    have h := Nat.mod_add_div z.val B
    rw [hdiv, Nat.mul_comm B] at h
    change z.val % B = i.val
    exact Nat.add_right_cancel (h.trans (hi.trans (Nat.add_comm _ _)))

theorem card_fineMembers {m T B : ℕ} (hT : 0 < T) (hB : 0 < B)
    (hm : m ≤ T * B) (S : Finset (Fin m)) (ρ w : ℕ → ℝ) (c : FineIndex T) :
    (fineMembers hT hB hm S ρ w c).card =
      (S.filter (fun z => fineKey hT hB hm ρ w z = c)).card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hdx : x.val / B = c.1.val :=
    congrArg (fun a : FineIndex T => a.1.val) (Finset.mem_filter.mp hx).2
  have hdy : y.val / B = c.1.val :=
    congrArg (fun a : FineIndex T => a.1.val) (Finset.mem_filter.mp hy).2
  have he' : x.val % B = y.val % B := congrArg Fin.val he
  apply Fin.ext
  have hx' := Nat.mod_add_div x.val B
  have hy' := Nat.mod_add_div y.val B
  rw [hdx, he'] at hx'
  rw [hdy] at hy'
  omega

theorem sum_card_fineMembers {m T B : ℕ} (hT : 0 < T) (hB : 0 < B)
    (hm : m ≤ T * B) (S : Finset (Fin m)) (ρ w : ℕ → ℝ) :
    (∑ c : FineIndex T, (fineMembers hT hB hm S ρ w c).card) = S.card := by
  classical
  simp_rw [card_fineMembers]
  exact (Finset.card_eq_sum_card_fiberwise (fun _ _ =>
    Finset.mem_univ _) : S.card = _).symm

theorem fine_diameter_of_key_eq {m T B : ℕ} (hT : 0 < T) (hB : 0 < B)
    (hm : m ≤ T * B) (ρ w : ℕ → ℝ) (z₁ z₂ : Fin m)
    (hρ₁ : ρ z₁ ∈ Set.Icc 0 1) (hρ₂ : ρ z₂ ∈ Set.Icc 0 1)
    (hw₁ : w z₁ ∈ Set.Icc 0 1) (hw₂ : w z₂ ∈ Set.Icc 0 1)
    (hkey : fineKey hT hB hm ρ w z₁ = fineKey hT hB hm ρ w z₂) :
    dist (markedPoint m ρ w z₁) (markedPoint m ρ w z₂) ≤ (B : ℝ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt z₁.isLt)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h₁ : (1 : ℝ) / T ≤ (B : ℝ) / m := by
    apply (div_le_div_iff₀ hT' hm').mpr
    simpa [mul_comm] using (show (m : ℝ) ≤ (T : ℝ) * B by exact_mod_cast hm)
  apply (dist_pi_le_iff (by positivity : 0 ≤ (B : ℝ) / m)).mpr
  intro j
  rw [Real.dist_eq]
  fin_cases j
  · have hdiv : z₁.val / B = z₂.val / B :=
      congrArg (fun a : FineIndex T => a.1.val) hkey
    have ha := Nat.mod_add_div z₁.val B
    have hb := Nat.mod_add_div z₂.val B
    rw [hdiv] at ha
    have hmod₁ := Nat.mod_lt z₁.val hB
    have hmod₂ := Nat.mod_lt z₂.val hB
    have hdiff₁ : z₁.val ≤ z₂.val + B := by omega
    have hdiff₂ : z₂.val ≤ z₁.val + B := by omega
    have H₁ : (z₁.val : ℝ) ≤ z₂.val + B := by exact_mod_cast hdiff₁
    have H₂ : (z₂.val : ℝ) ≤ z₁.val + B := by exact_mod_cast hdiff₂
    change |(z₁.val : ℝ) / m - (z₂.val : ℝ) / m| ≤ (B : ℝ) / m
    rw [← sub_div, abs_div, abs_of_pos hm']
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm'.le
  · exact (abs_sub_le_inv_of_gridIndex_eq hT hρ₁ hρ₂
      (congrArg (fun a : FineIndex T => a.2.1) hkey)).trans h₁
  · exact (abs_sub_le_inv_of_gridIndex_eq hT hw₁ hw₂
      (congrArg (fun a : FineIndex T => a.2.2) hkey)).trans h₁

end Erdos963
