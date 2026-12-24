module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Rule

/-! Gases of oriented edges with equal numbers of departures and arrivals at every
site. With one factorial for the matchings at each site they are gases of loops -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] {s t : D → V} {f : D → ℝ≥0∞}

/-- The number of matchings of departures with arrivals. -/
def matchings (m : V → ℕ) : ℝ≥0∞ := ∏ x, ((m x).factorial : ℝ≥0∞)

omit [DecidableEq V] in
theorem matchings_zero : matchings (0 : V → ℕ) = 1 := by simp [matchings]

theorem matchings_unit (m : V → ℕ) (x : V) :
    matchings (m + unit x) = ((m x : ℝ≥0∞) + 1) * matchings m := by
  rw [matchings, matchings, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ (fun y => ((m y).factorial : ℝ≥0∞)) (Finset.mem_univ x), ← mul_assoc]
  congr 1
  · simp [unit, Nat.factorial_succ]
  · refine Finset.prod_congr rfl fun y hy => ?_
    simp [unit, (Finset.mem_erase.mp hy).1]

/-- An observable which vanishes away from the starting point. -/
theorem soup_origin {L A : Type*} [AddCommMonoid A] {μ : L → A} {ρ : L → ℝ≥0∞} {F : A → ℝ≥0∞}
    (h : ∀ m l, F (m + μ l) = 0) (m : A) : soup μ ρ F m = F m := by
  refine le_antisymm ((soup_le_add_step).trans (le_of_eq ?_)) le_soup
  have hz : step μ ρ F = fun _ => 0 * 1 := funext fun m => by simp [step, h]
  rw [hz, soup_const_mul]
  simp

omit [DecidableEq V] in
/-- A weighted reading of one gas through a projection of its state. -/
theorem additive_soup {L A : Type*} [AddCommMonoid A] {μ : L → A} {ρ : L → ℝ≥0∞} (w : A → ℝ≥0∞)
    (π : A → V → ℕ) : Additive fun F => soup μ ρ (fun p => w p * F (π p)) 0 := by
  intro F
  have h : (fun p => w p * F (π p)) = fun p => ∑' k, F k * (w p * atom k (π p)) := by
    funext p
    conv_lhs => rw [atom_expand F]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => mul_left_comm _ _ _
  change soup μ ρ _ 0 = _
  rw [h, soup_tsum]
  exact tsum_congr fun k => soup_const_mul _ _

/-- The departures and the arrivals of one oriented edge. -/
def dartCount (s t : D → V) (d : D) : (V → ℕ) × (V → ℕ) := (unit (s d),unit (t d))

/-- The balanced configurations with their matchings. -/
def balance (p : (V → ℕ) × (V → ℕ)) : ℝ≥0∞ := if p.1 = p.2 then matchings p.1 else 0

/-- The configurations with an open strand from `x` to `y`. -/
def strand (x y : V) (F : (V → ℕ) → ℝ≥0∞) (p : (V → ℕ) × (V → ℕ)) : ℝ≥0∞ :=
  if p.1 + unit x = p.2 + unit y then matchings (p.1 + unit x) * F p.1 else 0

/-- Take a departure from `y` out of the configurations. -/
def depart (x y : V) (F : (V → ℕ) → ℝ≥0∞) (p : (V → ℕ) × (V → ℕ)) : ℝ≥0∞ :=
  if p.1 + unit x = p.2 + unit y then matchings (p.1 - unit y + unit x) * F p.1 else 0

theorem strand_split (x y : V) (F : (V → ℕ) → ℝ≥0∞) (p : (V → ℕ) × (V → ℕ)) :
    strand x y F p = (if y = x then balance p * F p.1 else 0) + (p.1 y : ℝ≥0∞) * depart x y F p := by
  by_cases hy : y = x
  · subst hy
    have hc : p.1 + unit y = p.2 + unit y ↔ p.1 = p.2 := add_left_inj _
    simp only [strand, balance, depart, hc, ite_true]
    split_ifs with h
    · rw [matchings_unit]
      by_cases h0 : p.1 y = 0
      · simp [h0]
      · have h1 : p.1 - unit y + unit y = p.1 := by
          funext z
          by_cases hz : z = y
          · subst hz
            simpa [unit] using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          · simp [unit, hz]
        rw [h1]
        ring
    · simp
  · simp only [strand, depart, hy, ite_false, zero_add]
    split_ifs with h
    · have h0 : p.1 y = p.2 y + 1 := by
        have := congrFun h y
        simpa [unit, hy] using this
      have h1 : p.1 - unit y + unit x + unit y = p.1 + unit x := by
        funext z
        by_cases hz : z = y
        · subst hz
          simp [unit, hy, h0]
        · simp [unit, hz]
      rw [← h1, matchings_unit]
      have h2 : (p.1 - unit y + unit x) y + 1 = p.1 y := by simp [unit, hy, h0]
      have h3 : (((p.1 - unit y + unit x) y : ℕ) : ℝ≥0∞) + 1 = (p.1 y : ℝ≥0∞) := by
        rw [← h2]
        push_cast
        rfl
      rw [h3, mul_assoc]
    · simp

omit [Fintype V] in
/-- Every departure from `x` belongs to one oriented edge. -/
theorem soup_departure (x : V) (H : (V → ℕ) × (V → ℕ) → ℝ≥0∞) :
    soup (dartCount s t) f (fun p => (p.1 x : ℝ≥0∞) * H p) 0 =
      ∑ d, if s d = x then f d * soup (dartCount s t) f (fun p => H (p + dartCount s t d)) 0 else 0 := by
  rw [soup_mark (ν := fun p : (V → ℕ) × (V → ℕ) => (p.1 x : ℝ≥0∞)) fun a b => by simp]
  have h : step (dartCount s t) (fun d => f d * ((dartCount s t d).1 x : ℝ≥0∞)) H = fun p =>
      ∑' d, (if s d = x then f d else 0) * H (p + dartCount s t d) := by
    funext p
    refine tsum_congr fun d => ?_
    by_cases hd : s d = x
    · simp [dartCount, unit, hd]
    · simp [dartCount, unit, hd, Ne.symm hd]
  rw [h, soup_tsum, tsum_fintype]
  simp only [Prod.fst_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [soup_const_mul, ite_mul, zero_mul]

theorem strand_rules (x : V) : Strand s t f 1
    (fun F => soup (dartCount s t) f (fun p => balance p * F p.1) 0) x
      fun y F => soup (dartCount s t) f (strand x y F) 0 where
  zero y := by
    have h : strand x y (fun _ => 0) = fun _ => 0 * 1 := funext fun p => by simp [strand]
    rw [h, soup_const_mul, zero_mul]
  leave F := by
    have h : (fun p : (V → ℕ) × (V → ℕ) => balance p * ((p.1 x : ℝ≥0∞) * F p.1)) =
        fun p => (p.1 x : ℝ≥0∞) * (balance p * F p.1) := funext fun p => mul_left_comm _ _ _
    rw [h, soup_departure]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · refine congrArg (fun H => f d * soup _ f H 0) (funext fun p => ?_)
      simp [balance, strand, dartCount, hd]
    · rfl
  extend y F := by
    have h : strand x y F = (fun p => if y = x then balance p * F p.1 else 0) +
        fun p => (p.1 y : ℝ≥0∞) * depart x y F p := funext fun p => strand_split x y F p
    rw [h, soup_add, soup_departure]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun d _ => ?_)
    · split_ifs with hy
      · rw [one_mul]
      · simpa using soup_const_mul (μ := dartCount s t) (ρ := f) (m := 0) 0 fun _ => 1
    · split_ifs with hd
      · refine congrArg (fun H => f d * soup _ f H 0) (funext fun p => ?_)
        have hc : p.1 + unit y + unit x = p.2 + unit (t d) + unit y ↔
            p.1 + unit x = p.2 + unit (t d) := by
          rw [add_right_comm, add_left_inj]
        have hs : p.1 + unit y - unit y = p.1 := funext fun z => Nat.add_sub_cancel _ _
        simp [depart, strand, dartCount, hd, hc, hs]
      · rfl

/-- Balanced gases of oriented edges are gases of loops. -/
theorem soup_directed (F : (V → ℕ) → ℝ≥0∞) :
    soup (dartCount s t) f (fun p => balance p * F p.1) 0 =
      soup (loopVisits s) (loopWeight s t f) F 0 := by
  have h := eq_soup_of_strand (s := s) (t := t) (f := f) (c := 1)
    (Λ := fun F => soup (dartCount s t) f (fun p => balance p * F p.1) 0) ?_
      (additive_soup balance Prod.fst) (fun x => strand_rules x) F
  · simpa only [one_mul] using h
  · refine (soup_origin (fun p d => ?_) 0).trans ?_
    · have h : (p + dartCount s t d).1 ≠ 0 := by
        intro h
        have := congrFun h (s d)
        simp [dartCount, unit] at this
      change balance (p + dartCount s t d) * atom 0 (p + dartCount s t d).1 = 0
      rw [show atom 0 (p + dartCount s t d).1 = 0 from ite_eq_right h, mul_zero]
    · simp [atom, balance, matchings_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
