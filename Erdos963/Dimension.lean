import Erdos963.Basic

open Filter

namespace Erdos963

/-- The dissociation dimension guaranteed for an arbitrary set of `n` reals. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)}

private theorem guaranteed_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∀ A : Finset ℝ, A.card = n →
      ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)} := by
  classical
  refine ⟨n, ?_⟩
  intro k hk
  let A : Finset ℝ := (Finset.range n).image (fun m : ℕ => (m : ℝ))
  have hA : A.card = n := by
    simp [A, Finset.card_image_of_injective _ Nat.cast_injective]
  obtain ⟨B, hB, hkB, _⟩ := hk A hA
  exact hkB.trans ((Finset.card_le_card hB).trans hA.le)

theorem le_f_of_guaranteed {n k : ℕ}
    (h : ∀ A : Finset ℝ, A.card = n →
      ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)) :
    k ≤ f n :=
  le_csSup (guaranteed_bddAbove n) h

theorem exists_dissociated_card_f (A : Finset ℝ) :
    ∃ B ⊆ A, f A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  let S := {k : ℕ | ∀ A₁ : Finset ℝ, A₁.card = A.card →
    ∃ B ⊆ A₁, k ≤ B.card ∧ AddDissociated (B : Set ℝ)}
  have hn : S.Nonempty := by
    refine ⟨0, ?_⟩
    intro A₁ _
    exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp⟩
  have hm : sSup S ∈ S := Nat.sSup_mem hn (guaranteed_bddAbove A.card)
  exact hm A rfl

/-- The subset form and the dimension form of the manuscript's second theorem
have the same quantified constant and threshold. -/
theorem theorem13_iff_dimension_lower_bound :
    Theorem13 ↔ ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      lowerBound n - C ≤ (f n : ℝ) := by
  constructor
  · rintro ⟨C, N, h⟩
    refine ⟨C, N, fun n hn => ?_⟩
    have hceil : ⌈lowerBound n - C⌉₊ ≤ f n :=
      le_f_of_guaranteed fun A hA => by
        obtain ⟨B, hB, hd, hb⟩ := h A (hA ▸ hn)
        exact ⟨B, hB, Nat.ceil_le.mpr (hA ▸ hb), hd⟩
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  · rintro ⟨C, N, h⟩
    refine ⟨C, N, fun A hA => ?_⟩
    obtain ⟨B, hB, hf, hd⟩ := exists_dissociated_card_f A
    exact ⟨B, hB, hd, (h A.card hA).trans (by exact_mod_cast hf)⟩

/-- The second-order lower bound implies the eventual version of Erdős's
floor-logarithm lower bound. -/
theorem eventually_floor_log_le_of_theorem13 (h : Theorem13) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ f n := by
  obtain ⟨C, N, h⟩ := theorem13_iff_dimension_lower_bound.mp h
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos hb
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := (Real.tendsto_logb_atTop hb).comp hn
  have hLL := (Real.tendsto_logb_atTop hb).comp hL
  have hslow := hLL.eventually (Real.isLittleO_log_id_atTop.bound
    (c := Real.log 2 / 36) (by positivity))
  filter_upwards [eventually_ge_atTop N, tendsto_atTop.1 hL (0 : ℝ),
    tendsto_atTop.1 hLL (max 1 (6 * C)), hslow] with n hN hL0 hLL0 hsmall
  let L := Real.logb 2 n
  let M := Real.logb 2 L
  change max 1 (6 * C) ≤ M at hLL0
  have hM : 0 ≤ M := by
    exact (by norm_num : (0 : ℝ) ≤ 1).trans ((le_max_left _ _).trans hLL0)
  have hMlarge : 6 * C ≤ M := (le_max_right _ _).trans hLL0
  have hlog : Real.logb 2 M ≤ M / 36 := by
    unfold Real.logb
    have hs : |Real.log M| ≤ (Real.log 2 / 36) * M := by
      change ‖Real.log M‖ ≤ (Real.log 2 / 36) * ‖M‖ at hsmall
      simpa [Real.norm_eq_abs, abs_of_nonneg hM] using hsmall
    apply (div_le_iff₀ hlog2).mpr
    calc
      Real.log M ≤ |Real.log M| := le_abs_self _
      _ ≤ (Real.log 2 / 36) * M := hs
      _ = M / 36 * Real.log 2 := by ring
  have hnlow : L ≤ lowerBound n - C := by
    change L ≤ L + 1 / 3 * M - 6 * Real.logb 2 M - C
    linarith
  have hle : (Nat.log 2 n : ℝ) ≤ (f n : ℝ) := by
    rw [← Real.natFloor_logb_natCast]
    exact (Nat.floor_le hL0).trans (hnlow.trans (h n hN))
  exact_mod_cast hle

end Erdos963
