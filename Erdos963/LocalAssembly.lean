import Erdos963.Basic
import ErdosProblems.Erdos1.Basic

open scoped BigOperators

namespace Erdos963

private theorem sum_cast_eq {ι : Type*} [Fintype ι] {p : ℕ} (e z : ι → ℤ) :
    ((∑ i, e i * z i : ℤ) : ZMod p) = ∑ i, (e i : ZMod p) * (z i : ZMod p) := by
  simp

private theorem sum_mod_eq {ι : Type*} [Fintype ι] {p : ℕ} (e z : ι → ℤ)
    (b : ZMod p) (h : ∀ i, (z i : ZMod p) = b) :
    (∑ i, (e i : ZMod p) * (z i : ZMod p)) = (∑ i, (e i : ZMod p)) * b := by
  simp_rw [h, Finset.sum_mul]

private theorem eq_zero_of_zmod_eq_zero_of_abs_lt {p : ℕ} {x : ℤ}
    (hx : (x : ZMod p) = 0) (h : |x| < (p : ℤ)) : x = 0 := by
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  exact Int.ofNat_lt.mp (by simpa only [Int.natAbs_natCast, Int.natCast_natAbs] using h)

/-- The three eliminations in the last step of the proof of Theorem 4.2.
The points indexed by `ι` are in the selected fine box. Those indexed by `κ`
are companions of the pivot in the coarse box. -/
theorem affineDissociated_of_two_moduli
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h p : ℕ} [Fact h.Prime]
    {z : ι → ℤ} {y : κ → ℤ} {v : ι → ℕ} {x₀ : ℤ}
    {b : ZMod h} {c : ZMod p}
    (hcount : Fintype.card κ < h)
    (hz_h : ∀ i, (z i : ZMod h) = b)
    (hy_h : ∀ j, (y j : ZMod h) = (x₀ : ZMod h))
    (hsep : (x₀ : ZMod h) ≠ b)
    (hz_p : ∀ i, (z i : ZMod p) = c + (v i : ZMod p))
    (hy_p : ∀ j, (y j : ZMod p) = (x₀ : ZMod p))
    (hv : Erdos1.BalancedModular p v)
    (hdiff : ∀ γ : κ → ℤ, Ternary γ → (∑ j, γ j * (y j - x₀)) = 0 → γ = 0) :
    AffineDissociated (Sum.elim z y) := by
  intro e he hbalance heq
  let ε : ι → ℤ := e ∘ Sum.inl
  let γ : κ → ℤ := e ∘ Sum.inr
  have hε : Ternary ε := fun i => he (Sum.inl i)
  have hγ : Ternary γ := fun j => he (Sum.inr j)
  have hb : (∑ i, ε i) + (∑ j, γ j) = 0 := by
    simpa [Fintype.sum_sum_type, ε, γ] using hbalance
  have hr : (∑ i, ε i * z i) + (∑ j, γ j * y j) = 0 := by
    simpa [Fintype.sum_sum_type, ε, γ] using heq
  have hb_h := congrArg (fun x : ℤ => (x : ZMod h)) hb
  have hr_h := congrArg (fun x : ℤ => (x : ZMod h)) hr
  push_cast at hb_h hr_h
  rw [sum_mod_eq ε z b hz_h, sum_mod_eq γ y (x₀ : ZMod h) hy_h] at hr_h
  have hC : (∑ i, (ε i : ZMod h)) = -(∑ j, (γ j : ZMod h)) :=
    eq_neg_of_add_eq_zero_left hb_h
  rw [hC, neg_mul, neg_add_eq_sub, ← mul_sub] at hr_h
  have hg_h : (∑ j, (γ j : ZMod h)) = 0 :=
    (mul_eq_zero.mp hr_h).resolve_right (sub_ne_zero.mpr hsep)
  have hg_cast : ((∑ j, γ j : ℤ) : ZMod h) = 0 := by simpa using hg_h
  have hg0 : (∑ j, γ j) = 0 :=
    eq_zero_of_zmod_eq_zero_of_abs_lt hg_cast
      ((abs_sum_coeff_le hγ).trans_lt (by exact_mod_cast hcount))
  have he0 : (∑ i, ε i) = 0 := by simpa [hg0] using hb
  have hgp : (∑ j, (γ j : ZMod p)) = 0 := by
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) hg0
  have hep : (∑ i, (ε i : ZMod p)) = 0 := by
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) he0
  have hr_p := congrArg (fun x : ℤ => (x : ZMod p)) hr
  push_cast at hr_p
  rw [sum_mod_eq γ y (x₀ : ZMod p) hy_p, hgp, zero_mul, add_zero] at hr_p
  simp_rw [hz_p, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hep, zero_mul,
    zero_add] at hr_p
  have hdiv : (p : ℤ) ∣ ∑ i, ε i * (v i : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using hr_p
  have hve : ε = 0 := hv ε hε he0 hdiv
  have hyr : (∑ j, γ j * y j) = 0 := by simpa [hve] using hr
  have hye : γ = 0 := hdiff γ hγ (by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg0, hyr])
  funext i
  cases i with
  | inl i => exact congrFun hve i
  | inr j => exact congrFun hye j

end Erdos963
