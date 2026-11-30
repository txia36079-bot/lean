import Erdos963.DyadicAssembly

open scoped BigOperators

namespace Erdos963

/-- Number of slots of coordinate `j` among the first `n` cyclic slots. -/
def cyclicCount (n : ℕ) (j : Fin 3) : ℕ := (n + 2 - j.val) / 3

/-- The active coordinate of a slot. -/
def cyclicCoord (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩

def cyclicMod (i : ℕ) (j : Fin 3) : ℕ := 2 ^ cyclicCount (i + 1) j

def cyclicScale (h : ℕ) (j : Fin 3) : ℕ := 2 ^ cyclicCount h j

def cyclicResid (i : ℕ) (j : Fin 3) : ℕ :=
  if j = cyclicCoord i then cyclicMod i j / 2 else 0

noncomputable def cyclicEta (h : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  c / (2 : ℝ) ^ (5 + (h - 1 - i) / 6)

theorem cyclicMod_pos (i : ℕ) (j : Fin 3) : 0 < cyclicMod i j := by
  unfold cyclicMod
  positivity

theorem cyclicScale_pos (h : ℕ) (j : Fin 3) : 0 < cyclicScale h j := by
  unfold cyclicScale
  positivity

theorem cyclicResid_lt (i : ℕ) (j : Fin 3) : cyclicResid i j < cyclicMod i j := by
  have h := cyclicMod_pos i j
  by_cases hj : j = cyclicCoord i
  · simp only [cyclicResid, ite_eq_left hj]
    omega
  · simpa [cyclicResid, hj] using h

theorem cyclicCount_mono (j : Fin 3) {n m : ℕ} (h : n ≤ m) :
    cyclicCount n j ≤ cyclicCount m j := by
  unfold cyclicCount
  omega

theorem cyclicCount_le_add_one (n : ℕ) (j l : Fin 3) :
    cyclicCount n j ≤ cyclicCount n l + 1 := by
  have hj := j.isLt
  have hl := l.isLt
  unfold cyclicCount
  omega

theorem cyclicCount_card (n : ℕ) (j : Fin 3) :
    cyclicCount n j = ((Finset.range n).filter (fun v => v % 3 = j.val)).card := by
  induction n with
  | zero =>
    have hj := j.isLt
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, cyclicCount]
    omega
  | succ n ih =>
    have hj := j.isLt
    have step : cyclicCount (n + 1) j =
        cyclicCount n j + (if n % 3 = j.val then 1 else 0) := by
      unfold cyclicCount
      split_ifs <;> omega
    rw [step, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hj'
    · rw [Finset.card_insert_of_notMem]
      simp
    · simp

theorem cyclicCount_sum (n : ℕ) : (∑ j : Fin 3, cyclicCount n j) = n := by
  rw [Fin.sum_univ_three]
  change (n + 2 - 0) / 3 + (n + 2 - 1) / 3 + (n + 2 - 2) / 3 = n
  omega

theorem cyclicScale_prod (h : ℕ) : (∏ j : Fin 3, cyclicScale h j) = 2 ^ h := by
  simp_rw [cyclicScale]
  rw [Finset.prod_pow_eq_pow_sum, cyclicCount_sum]

theorem cyclicMod_prod (i : ℕ) : (∏ j : Fin 3, cyclicMod i j) = 2 ^ (i + 1) :=
  cyclicScale_prod (i + 1)

theorem cyclicMod_le_two_mul (i : ℕ) (j l : Fin 3) : cyclicMod i j ≤ 2 * cyclicMod i l := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (cyclicCount_le_add_one (i+1) j l)
  simpa only [cyclicMod, pow_succ', Nat.mul_comm] using hh

theorem cyclicMod_dvd_scale (i h : ℕ) (j : Fin 3) (hi : i < h) :
    cyclicMod i j ∣ cyclicScale h j :=
  pow_dvd_pow _ (cyclicCount_mono j (Nat.succ_le_of_lt hi))

private theorem cyclicCount_step_three (n : ℕ) (j : Fin 3) :
    cyclicCount (n + 3) j = cyclicCount n j + 1 := by
  have hj := j.isLt
  unfold cyclicCount
  omega

private theorem cyclicCount_active_pos (i : ℕ) : 0 < cyclicCount (i + 1) (cyclicCoord i) := by
  unfold cyclicCount cyclicCoord
  change 0 < (i + 1 + 2 - i % 3) / 3
  omega

private theorem cyclicMod_half_active (i : ℕ) :
    cyclicMod i (cyclicCoord i) / 2 = 2 ^ (cyclicCount (i + 1) (cyclicCoord i) - 1) := by
  have hpos := cyclicCount_active_pos i
  have he : cyclicCount (i + 1) (cyclicCoord i) = (cyclicCount (i + 1) (cyclicCoord i) - 1) + 1 := by
    omega
  unfold cyclicMod
  conv_lhs => rw [he, pow_succ]
  exact Nat.mul_div_cancel _ (by decide)

private theorem cyclicMod_not_dvd_residue (i : ℕ) :
    ¬ (cyclicMod i (cyclicCoord i) : ℤ) ∣ (cyclicResid i (cyclicCoord i) : ℤ) := by
  intro hd
  have hdiv : cyclicMod i (cyclicCoord i) ∣ cyclicResid i (cyclicCoord i) := by exact_mod_cast hd
  have hpositive : 0 < cyclicResid i (cyclicCoord i) := by
    rw [cyclicResid, ite_eq_left rfl, cyclicMod_half_active]
    positivity
  exact (not_le_of_gt (cyclicResid_lt i (cyclicCoord i))) (Nat.le_of_dvd hpositive hdiv)

private theorem cyclicMod_dvd_later_residue {i l : ℕ} (hil : i < l) :
    cyclicMod i (cyclicCoord i) ∣ cyclicResid l (cyclicCoord i) := by
  by_cases hcoord : cyclicCoord i = cyclicCoord l
  · have hmod : i % 3 = l % 3 := congrArg Fin.val hcoord
    have hgap : i + 1 + 3 ≤ l + 1 := by omega
    have hcount := cyclicCount_mono (cyclicCoord i) hgap
    rw [cyclicCount_step_three] at hcount
    rw [cyclicResid, ite_eq_left hcoord, hcoord, cyclicMod_half_active]
    have hexp : cyclicCount (i + 1) (cyclicCoord l) ≤ cyclicCount (l + 1) (cyclicCoord l) - 1 := by
      rw [hcoord] at hcount
      omega
    exact pow_dvd_pow _ hexp
  · simp [cyclicResid, hcoord]

private theorem sum_halves_six_bound (h : ℕ) :
    (∑ i ∈ Finset.range h, (1 / 2 : ℝ) ^ (i / 6)) ≤ 12 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hsmall : h < 6
    · calc
        _ = ∑ i ∈ Finset.range h, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hit := Finset.mem_range.mp hi
          rw [show i / 6 = 0 by omega, pow_zero]
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast show h ≤ 12 by omega
    · let n := h - 6
      have hn : n < h := by dsimp [n]; omega
      have hh : h = 6 + n := by dsimp [n]; omega
      rw [hh, Finset.sum_range_add]
      have hfirst : (∑ i ∈ Finset.range 6, (1 / 2 : ℝ) ^ (i / 6)) = 6 := by
        norm_num [Finset.sum_range_succ]
      have hrest : (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ ((6 + i) / 6)) =
          (1 / 2) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i / 6) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [show (6 + i) / 6 = i / 6 + 1 by omega, pow_succ']
      rw [hfirst, hrest]
      linarith [ih n hn]

theorem sum_cyclic_geometric_le (h : ℕ) :
    (∑ i : Fin h, 1 / (2 : ℝ) ^ ((h - 1 - i.val) / 6)) ≤ 12 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ ((h - 1 - i) / 6))]
  calc
    _ = ∑ i ∈ Finset.range h, (1 / 2 : ℝ) ^ (i / 6) := by
      simpa only [one_div_pow, Nat.sub_sub] using
        (Finset.sum_range_reflect (fun i => (1 / 2 : ℝ) ^ (i / 6)) h)
    _ ≤ 12 := sum_halves_six_bound h

theorem sum_cyclicEta_le (h : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ i : Fin h, cyclicEta h c i.val) ≤ 3 * c / 8 := by
  rw [Fin.sum_univ_eq_sum_range]
  have hequiv (i : ℕ) : c / (2 : ℝ) ^ (5 + i / 6) = c / 32 * (1 / 2 : ℝ) ^ (i / 6) := by
    rw [pow_add, div_pow, one_pow]
    norm_num
    ring
  calc
    _ = ∑ i ∈ Finset.range h, c / (2 : ℝ) ^ (5 + i / 6) := by
      simpa only [cyclicEta, Nat.sub_sub] using
        (Finset.sum_range_reflect (fun i => c / (2 : ℝ) ^ (5 + i / 6)) h)
    _ = c / 32 * ∑ i ∈ Finset.range h, (1 / 2 : ℝ) ^ (i / 6) := by
      simp_rw [hequiv, ← Finset.mul_sum]
    _ ≤ c / 32 * 12 := mul_le_mul_of_nonneg_left (sum_halves_six_bound h) (by positivity)
    _ = _ := by ring

/-- Positive sequences that more than double at each step are dissociated. -/
theorem signedDissociated_of_doubling {k : ℕ} (y : Fin k → ℝ)
    (hy : ∀ i, 0 < y i)
    (hgap : ∀ i j : Fin k, i.val + 1 = j.val → 2 * y i < y j) :
    SignedDissociated y := by
  classical
  let y' (j : ℕ) : ℝ := if hj : j < k then y ⟨j, hj⟩ else 0
  have hy' (j : Fin k) : y' j.val = y j := by simp [y', j.isLt]
  have hpref (j : ℕ) (hj : j < k) : (∑ r ∈ Finset.range j, y' r) < y ⟨j, hj⟩ := by
    induction j with
    | zero => simpa using hy ⟨0,hj⟩
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hj' : j < k := by omega
      have hgap' := hgap ⟨j, hj'⟩ ⟨j+1,hj⟩ rfl
      have hprev := ih hj'
      rw [hy' ⟨j,hj'⟩]
      linarith
  let empty : Fin 0 → ℝ := Fin.elim0
  have hempty : SignedDissociated empty := by
    intro e he hz
    exact Subsingleton.elim _ _
  have hd := hempty.adjoin_range (y := y) (by
    intro j
    have hs : (∑ i ∈ Finset.univ.filter (· < j), |y i|) =
        ∑ i ∈ Finset.range j.val, y' i := by
      apply Finset.sum_bij (fun i _ => i.val)
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ i' _ he
        exact Fin.ext he
      · intro r hr
        have hlt := Finset.mem_range.mp hr
        let i : Fin k := ⟨r, hlt.trans j.isLt⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro i hi
        rw [abs_of_pos (hy _), hy']
    simpa [hs] using hpref j.val j.isLt)
  let E : Fin k ≃ Fin 0 ⊕ Fin k := (Equiv.emptySum _ _).symm
  have heq : Sum.elim empty y ∘ E = y := by
    funext j
    rfl
  rw [← heq]
  exact hd.comp_equiv E

/-- The cyclic low digits eliminate any ternary relation before the terminal
lacunary sequence eliminates its remaining coefficients. -/
theorem cyclicElimination {h k : ℕ} {c : ℝ}
    (a : Fin h → ℝ) (y : Fin k → ℝ) (θ : Fin 3 → ℝ)
    (hc : c = 1 ∨ (c = 2 ∧ k = 0))
    (hLow : ∀ (i : Fin h) (j : Fin 3), ∃ t : ℤ,
      (cyclicMod i.val j : ℤ) ∣ t - (cyclicResid i.val j : ℤ) ∧
      |(cyclicScale h j : ℝ) * θ j * a i - (t : ℝ)| < cyclicEta h c i.val)
    (hTail : ∀ (r : Fin k) (j : Fin 3), ∃ t : ℤ,
      (cyclicScale h j : ℤ) ∣ t ∧
      |(cyclicScale h j : ℝ) * θ j * y r - (t : ℝ)| < 1 / (4 * (k : ℝ)))
    (hy : ∀ r, 0 < y r)
    (hgap : ∀ i j : Fin k, i.val + 1 = j.val → 2 * y i < y j) :
    SignedDissociated (Sum.elim a y) := by
  classical
  choose tA htA using hLow
  choose tY htY using hTail
  let x : Fin h ⊕ Fin k → ℝ := Sum.elim a y
  let t (j : Fin 3) : Fin h ⊕ Fin k → ℤ :=
    Sum.elim (fun i => tA i j) (fun r => tY r j)
  have cnonneg : 0 ≤ c := by rcases hc with rfl | ⟨rfl, _⟩ <;> norm_num
  have hbudget :
      (∑ i : Fin h, cyclicEta h c i.val) + (∑ _r : Fin k, 1 / (4 * (k : ℝ))) < 1 := by
    have hη := sum_cyclicEta_le h cnonneg
    have hterm : (∑ _r : Fin k, 1 / (4 * (k : ℝ))) ≤ (1 / 4 : ℝ) := by
      by_cases hk : k = 0
      · simp [hk]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        field_simp
        norm_num
    rcases hc with rfl | ⟨rfl, rfl⟩
    · linarith
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      linarith
  have herror (j : Fin 3) :
      (∑ q, |(t j q : ℝ) - (cyclicScale h j : ℝ) * θ j * x q|) < 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ i, |(tA i j : ℝ) - (cyclicScale h j : ℝ) * θ j * a i|) +
      (∑ r, |(tY r j : ℝ) - (cyclicScale h j : ℝ) * θ j * y r|) < 1
    refine (add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)).trans_lt hbudget
    · intro i _
      simpa only [abs_sub_comm] using (htA i j).2.le
    · intro r _
      simpa only [abs_sub_comm] using (htY r j).2.le
  intro e he hzero
  have hzero' : ∑ q, (e q : ℝ) * x q = 0 := hzero
  have hz (j : Fin 3) : (∑ q, e q * t j q) = 0 := by
    have hscale :
        (∑ q, (e q : ℝ) * ((cyclicScale h j : ℝ) * θ j * x q)) =
          ((cyclicScale h j : ℝ) * θ j) * (∑ q, (e q : ℝ) * x q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    apply integer_eq_zero_of_abs_lt_one
    have hcast : (((∑ q, e q * t j q) : ℤ) : ℝ) =
        (∑ q, (e q : ℝ) * ((t j q : ℝ) - (cyclicScale h j : ℝ) * θ j * x q)) := by
      push_cast
      simp_rw [mul_sub, Finset.sum_sub_distrib, hscale, hzero', mul_zero, sub_zero]
    rw [hcast]
    exact (abs_weighted_sum_le he _).trans_lt (herror j)
  have heA : ∀ i : Fin h, e (Sum.inl i) = 0 := by
    by_contra! hbad
    obtain ⟨i₀, hi₀⟩ := hbad
    let U := (Finset.univ : Finset (Fin h)).filter (fun i => e (Sum.inl i) ≠ 0)
    have hU : U.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image U Fin.val hU
    let j := cyclicCoord i.val
    let m : ℤ := cyclicMod i.val j
    have hne : e (Sum.inl i) ≠ 0 := (Finset.mem_filter.mp hi).2
    have hrestdvd : m ∣ (∑ l ∈ (Finset.univ : Finset (Fin h)).erase i, e (Sum.inl l) * tA l j) := by
      apply Finset.dvd_sum
      intro l hl
      by_cases hlA : e (Sum.inl l) = 0
      · simp [hlA]
      · have hlU : l ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlA⟩
        have hlev := hmin l hlU
        have hnevl : i.val ≠ l.val := fun hval => (Finset.mem_erase.mp hl).1 (Fin.ext hval.symm)
        have hlt : i.val < l.val := lt_of_le_of_ne hlev hnevl
        have hmono : (cyclicMod i.val j : ℤ) ∣ (cyclicMod l.val j : ℤ) := by
          exact_mod_cast (pow_dvd_pow (2 : ℕ) (cyclicCount_mono j (show i.val + 1 ≤ l.val + 1 by omega)))
        have hres : m ∣ (cyclicResid l.val j : ℤ) := by
          change (cyclicMod i.val (cyclicCoord i.val) : ℤ) ∣
            (cyclicResid l.val (cyclicCoord i.val) : ℤ)
          exact_mod_cast (cyclicMod_dvd_later_residue hlt)
        have hdiv := dvd_add (hmono.trans (htA l j).1) hres
        rw [sub_add_cancel] at hdiv
        exact dvd_mul_of_dvd_right hdiv _
    have htaildvd : m ∣ (∑ r : Fin k, e (Sum.inr r) * tY r j) := by
      apply Finset.dvd_sum
      intro r _
      have hmj : m ∣ (cyclicScale h j : ℤ) := by
        change (cyclicMod i.val j : ℤ) ∣ (cyclicScale h j : ℤ)
        exact_mod_cast (cyclicMod_dvd_scale i.val h j i.isLt)
      exact dvd_mul_of_dvd_right (hmj.trans (htY r j).1) _
    have hzj := hz j
    rw [Fintype.sum_sum_type] at hzj
    change (∑ l : Fin h, e (Sum.inl l) * tA l j) +
      (∑ r : Fin k, e (Sum.inr r) * tY r j) = 0 at hzj
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hzj
    have hsingle : m ∣ e (Sum.inl i) * tA i j := by
      have heq : e (Sum.inl i) * tA i j =
          -( (∑ l ∈ (Finset.univ : Finset (Fin h)).erase i, e (Sum.inl l) * tA l j) +
            (∑ r : Fin k, e (Sum.inr r) * tY r j)) := by linarith
      rw [heq]
      exact dvd_neg.mpr (dvd_add hrestdvd htaildvd)
    have hsign : e (Sum.inl i) = -1 ∨ e (Sum.inl i) = 1 := by
      have hh := abs_le.mp (he (Sum.inl i))
      omega
    have hterm : m ∣ tA i j := by
      rcases hsign with hsign | hsign <;> simpa [hsign] using hsingle
    have hres := dvd_sub hterm (htA i j).1
    have hh : m ∣ (cyclicResid i.val j : ℤ) := by
      convert hres using 1
      ring
    exact cyclicMod_not_dvd_residue i.val hh
  have heY : (fun r : Fin k => e (Sum.inr r)) = 0 := by
    apply signedDissociated_of_doubling y hy hgap
    · exact fun r => he (Sum.inr r)
    · rw [Fintype.sum_sum_type] at hzero'
      change (∑ i : Fin h, (e (Sum.inl i) : ℝ) * a i) +
        (∑ r : Fin k, (e (Sum.inr r) : ℝ) * y r) = 0 at hzero'
      simpa [heA] using hzero'
  funext q
  cases q with
  | inl i => exact heA i
  | inr r => exact congrFun heY r

end Erdos963
