import Erdos963.Labels

open scoped BigOperators

namespace Erdos963

theorem balancedModular_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : ι → ℕ} {q : ℕ} (hc : Erdos1.BalancedModular q c) (E : κ ≃ ι) :
    Erdos1.BalancedModular q (c ∘ E) := by
  intro e he hb hr
  let e' : ι → ℤ := e ∘ E.symm
  have h₁ : (∑ i, e' i) = ∑ j, e j := by
    exact Fintype.sum_equiv E.symm _ _ fun _ => rfl
  have h₂ : (∑ i, e' i * (c i : ℤ)) = ∑ j, e j * ((c ∘ E) j : ℤ) := by
    apply Fintype.sum_equiv E.symm
    intro j
    simp [e']
  have hz := hc e' (fun i => he (E.symm i)) (h₁.trans hb) (h₂.symm ▸ hr)
  funext j
  simpa [e'] using congrFun hz (E j)

private theorem sum_binary (t : ℕ) :
    (∑ j : Fin t, (2 : ℤ) ^ j.val) = 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

theorem seedLabels_nonneg {ι : Type*} (q t : ℕ) (c : ι → ℕ) :
    ∀ i, 0 ≤ seedLabels q t c i := by
  intro i
  cases i with
  | inl i =>
    change 0 ≤ (t + 1 : ℤ) * (c i : ℤ)
    positivity
  | inr j =>
    change 0 ≤ (t + 1 : ℤ) * (q : ℤ) * (2 : ℤ) ^ j.val + 1
    positivity

theorem seedLabels_weight_le {ι : Type*} [Fintype ι]
    {q t : ℕ} {c : ι → ℕ} (hq : 0 < q) (hc : ∀ i, c i < q)
    (hr : 0 < Fintype.card ι) (ht : (2 : ℕ) ^ t ≤ 2 * Fintype.card ι) :
    1 + (∑ i, seedLabels q t c i) ≤ 4 * (t + 1 : ℤ) * q * Fintype.card ι := by
  let s : ℤ := t + 1
  let Q : ℤ := q
  let r : ℤ := Fintype.card ι
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hR : 1 ≤ r := by dsimp [r]; exact_mod_cast hr
  have h₁ : (∑ i, s * (c i : ℤ)) ≤ r * (s * Q) := by
    calc
      _ ≤ ∑ _i : ι, s * Q := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by dsimp [Q]; exact_mod_cast (hc i).le) hs
      _ = _ := by simp [r]
  have h₂ : (∑ j : Fin t, (s * Q * (2 : ℤ) ^ j.val + 1)) =
      s * Q * ((2 : ℤ) ^ t - 1) + t := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_binary]
    simp
  have ht' : (2 : ℤ) ^ t ≤ 2 * r := by dsimp [r]; exact_mod_cast ht
  have hsQr : s ≤ s * Q * r := by
    have hh : 1 ≤ Q * r := by exact one_le_mul_of_one_le_of_one_le hQ hR
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh hs
  have hProd : 0 ≤ s * Q := mul_nonneg hs (by omega)
  rw [Fintype.sum_sum_type]
  change 1 + ((∑ i, s * (c i : ℤ)) + ∑ j : Fin t, (s * Q * (2 : ℤ) ^ j.val + 1)) ≤
    4 * s * Q * r
  rw [h₂]
  have hbound := mul_le_mul_of_nonneg_left ht' hProd
  have hs' : s = (t : ℤ) + 1 := rfl
  linarith only [h₁, hbound, hsQr, hProd, hs']

/-- The explicit seed from the reflected-layer construction with logarithmic
binary padding. `q` is the original modulus and `r` the original number of labels. -/
theorem exists_reflected_seed (k : ℕ) :
    let r := Erdos1b.graphSize k
    let q := Erdos1b.modulus k
    let t := Nat.clog 2 r
    ∃ v : Fin (r + t) → ℤ, AffineDissociated v ∧ (∀ i, 0 ≤ v i) ∧
      1 + (∑ i, v i) ≤ 4 * (t + 1 : ℤ) * q * r := by
  let r := Erdos1b.graphSize k
  let q := Erdos1b.modulus k
  let t := Nat.clog 2 r
  let s := Erdos1b.halfRows k - 1
  let E : Fin r ≃ Erdos1b.ReflectedVertex k s :=
    (Fintype.equivFinOfCardEq (by
      rw [Erdos1b.card_reflectedVertex, Erdos1b.reflectedSize_halfRows]
      : Fintype.card (Erdos1b.ReflectedVertex k s) = r)).symm
  let c : Fin r → ℕ := Erdos1b.reflectedLabel k s ∘ E
  let F : Fin (r + t) ≃ Fin r ⊕ Fin t := finSumFinEquiv.symm
  have hq : 0 < q := Erdos1b.modulus_pos k
  have hq' : q = Erdos1b.reflectedModulus k s := rfl
  have hc : Erdos1.BalancedModular q c :=
    balancedModular_comp_equiv (Erdos1b.balancedModular_reflectedLabel k s) E
  have hlabel : ∀ i, c i < q := fun i => Erdos1b.reflectedLabel_lt k s (E i)
  have hr : 0 < r := Erdos1b.graphSize_pos k
  have ht : (2 : ℕ) ^ t ≤ 2 * r := by
    by_cases hr1 : r = 1
    · simp [t, hr1]
    · have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < r by omega)
      have htpos : 0 < t := by
        dsimp [t]
        exact (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).2 (by simp; omega)
      have hteq : t = (t - 1) + 1 := by omega
      calc
        2 ^ t = 2 ^ (t - 1) * 2 := by
          rw [← pow_succ, ← hteq]
        _ ≤ 2 * r := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.le_of_lt hpred)
  refine ⟨seedLabels q t c ∘ F, (affineDissociated_seedLabels hq hc).comp_equiv F,
    fun i => seedLabels_nonneg q t c (F i), ?_⟩
  have hsum := Fintype.sum_equiv F
    (fun i => (seedLabels q t c ∘ F) i) (seedLabels q t c) (fun _ => rfl)
  calc
    _ = 1 + ∑ i, seedLabels q t c i := congrArg (1 + ·) hsum
    _ ≤ _ := by
      simpa only [Fintype.card_fin] using
        seedLabels_weight_le hq hlabel (by simpa using hr) (by simpa using ht)

end Erdos963
