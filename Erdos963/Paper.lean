import Erdos963.Dispersion
import Erdos963.PaperFormulations
import Erdos963.SecondOrderUpper
import Erdos963.SingleBlock
import Erdos963.UniformLowerBound

open Filter
open scoped Asymptotics

namespace Erdos963

/-- Lemma 1.4 stated using the maximum dissociated subset size. -/
theorem positive_integer_reduction_rank (A : Finset ℝ) :
    ∃ P : Finset ℤ, (∀ a ∈ P, 0 < a) ∧ A.card / 2 ≤ P.card ∧
      A.card ≤ 2 * P.card + 1 ∧ r P ≤ r A := by
  obtain ⟨P, hpos, hcard, hdiv, hlift⟩ := exists_positive_integer_reduction A
  refine ⟨P, hpos, hdiv, hcard, r_le P ?_⟩
  intro B hBP hB
  obtain ⟨D, hDA, hD, heq⟩ := hlift B hBP hB
  rw [← heq]
  exact card_le_r hDA hD

/-- Lemma 2.1 in the paper's rank notation. -/
theorem single_block_rank_bound (Q : Finset ℤ) (u : ℝ) (hu : 0 < u)
    (hQ : ∀ a ∈ Q, (a : ℝ) ∈ Set.Icc u (2 * u)) : Q.card < 4 * 2 ^ r Q :=
  single_block_card_lt Q (r Q) u hu hQ (fun _ hB hd => card_le_r hB hd)

/-- Theorem 2.2 in terms of the maximum multiplicity over ratio-two intervals. -/
theorem dispersion_rank_bound (P : Finset ℤ) (hP : P.Nonempty)
    (hpos : ∀ a ∈ P, 0 < a) (hD : (64 : ℝ) ≤ (P.card : ℝ) / maxBlockMultiplicity P) :
    Nat.log 2 P.card + 1 ≤ r P := by
  have hm : (0 : ℝ) < maxBlockMultiplicity P := by
    exact_mod_cast maxBlockMultiplicity_pos P hP hpos
  have hM : (64 : ℝ) * maxBlockMultiplicity P ≤ P.card := (le_div_iff₀ hm).mp hD
  exact rank_of_dispersion dispersion_dissociated P hP hpos (by exact_mod_cast hM)

/-- Theorem 1.2. -/
theorem theorem_1_2 (n : ℕ) (hn : 0 < n) : Nat.log 2 n - 8 ≤ f n :=
  uniform_lower_bound_of_branches single_block_card_lt dispersion_dissociated hn

/-- The two-sided second-order asymptotic stated in the abstract. -/
theorem erdos963_second_order_theta :
    (fun n : ℕ => (f n : ℝ) - Real.logb 2 n) =Θ[atTop]
      (fun n : ℕ => Real.logb 2 (Real.logb 2 n)) :=
  second_order_theta_of_theorem13 theorem_1_3

end Erdos963
