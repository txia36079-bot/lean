import Erdos963.Dimension
import Erdos963.Global
import Erdos963.LocalBudgets
import Erdos963.PivotExtraction
import Erdos963.ScalableLabels
import Erdos963.SmallPrimeBudget

open Filter

namespace Erdos963

/-- The doubly marked local bound holds even at density one quarter. -/
theorem doubly_marked_local_bound : LocalBound42 4 := by
  obtain ⟨C, N₀, hlabels⟩ := exists_scalable_labels
  obtain ⟨N₁, hbounds⟩ := eventually_atTop.mp
    ((eventually_local_numeric_budgets 1024 (by decide) C).and
      (eventually_localFineWidth_le.and eventually_small_prime_budget))
  refine ⟨C + localSizeLoss 1024, max N₀ N₁, ?_⟩
  intro m hm S hS hdensity ρ w hmarks
  obtain ⟨g, P, v, hg, _hweight, hPlo, hPhi, hgL, hrank, hv⟩ :=
    hlabels m ((le_max_left _ _).trans hm)
  obtain ⟨hnumeric, hwidth, hmajority⟩ :=
    hbounds m ((le_max_right _ _).trans hm)
  have hn := hnumeric g P hPlo hPhi hgL hrank
  let Q : LocalBudget m (C + localSizeLoss 1024) :=
    { T := localFineCount m
      B := localFineWidth m
      K := localCoarseCount m
      H := localSmallBase 1024 m
      P := P
      g := g
      v := v
      fine_pos := hn.fine_pos
      width_pos := hn.width_pos
      coarse_pos := hn.coarse_pos
      small_pos := hn.small_pos
      large_pos := hn.large_pos
      label_pos := hg
      fine_cover := hn.fine_cover
      small_nonempty := hn.small_nonempty
      large_nonempty := hn.large_nonempty
      majority := hmajority (localFineWidth m) hwidth
      sieve := hn.sieve
      distinct_primes := hn.distinct_primes
      balanced_modular := fun p hp => hv p (mem_primesInWindow.mp hp).1.le
      coarse_budget := hn.coarse_budget }
  obtain ⟨h, hh, p, hp, X, hX, hXS, hsize, hfine⟩ :=
    exists_fine_pivots Q S hS hdensity ρ w hmarks
  exact exists_marked_local_of_candidate_pivots Q S hS ρ w hmarks
    h p hh hp X hX hXS hsize hfine

/-- Theorem 1.3 for arbitrary finite sets of real numbers. -/
theorem theorem_1_3 : Theorem13 :=
  theorem13_of_localBound42 doubly_marked_local_bound

/-- Theorem 1.3 in the manuscript's dimension notation. -/
theorem erdos963_second_order_lower_bound :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      Real.logb 2 n + (1 / 3 : ℝ) * Real.logb 2 (Real.logb 2 n) -
        6 * Real.logb 2 (Real.logb 2 (Real.logb 2 n)) - C ≤ (f n : ℝ) :=
  theorem13_iff_dimension_lower_bound.mp theorem_1_3

/-- The eventual floor-logarithm consequence of Theorem 1.3. -/
theorem erdos963_floor_log_eventually :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ f n :=
  eventually_floor_log_le_of_theorem13 theorem_1_3

end Erdos963
