module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Crowd
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The number of the sites with a large weight in a finite set has all moments of
the order of the mean number, if separated sites are rarely all heavy,
continuity/scalar-variance/shell.md (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Site → Ω → ℝ}

/-- Separated sites are rarely all heavy, continuity/span.md (1). -/
def IsLoose (μ : Measure Ω) (D : Site → Ω → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0, ∀ s : ℝ, 2 ≤ s → ∀ f : Fin k → Site,
    (∀ i j, i ≠ j → Real.log s ≤ dist (f i) (f j)) →
      μ {ω | ∀ j, s < D (f j) ω} ≤ C * ENNReal.ofReal (s ^ (-(9/5 * k) : ℝ))

/-- The number of the sites of B with weight above 2 ^ j. -/
def heavy (D : Site → Ω → ℝ) (B : Finset Site) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ x ∈ B, {ω | (2:ℝ) ^ j < D x ω}.indicator 1 ω

theorem measurable_heavy (hD : ∀ x, Measurable (D x)) (B : Finset Site) (j : ℕ) :
    Measurable (heavy D B j) :=
  Finset.measurable_fun_sum _ fun x _ =>
    measurable_one.indicator (measurableSet_lt measurable_const (hD x))

omit [MeasurableSpace Ω] in
theorem heavy_eq (B : Finset Site) (j : ℕ) (ω : Ω) :
    heavy D B j ω = ((open Classical in B.filter fun x => (2:ℝ) ^ j < D x ω).card : ℝ≥0∞) := by
  classical
  rw [heavy, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Set.indicator_apply]
  by_cases h : (2:ℝ) ^ j < D x ω <;> simp [h]

omit [MeasurableSpace Ω] in
theorem heavy_le (B : Finset Site) (j : ℕ) (ω : Ω) : heavy D B j ω ≤ B.card := by
  classical
  rw [heavy_eq]
  exact_mod_cast Finset.card_filter_le _ _

/-- The density of the heavy sites, with the power of the logarithm. -/
def rarity (j : ℕ) : ℝ≥0∞ := (2 * j + 1) ^ 3 * ENNReal.ofReal (((2:ℝ) ^ j) ^ (-(9/5) : ℝ))

omit [MeasurableSpace Ω] in
theorem heavy_pow_le (B : Finset Site) (j k : ℕ) (ω : Ω) :
    heavy D B j ω ^ k ≤ (2 * k * (2 * j + 1) ^ 3) ^ k +
      2 ^ k * ∑ f ∈ tuples j k B, {ω | ∀ i, (2:ℝ) ^ j < D (f i) ω}.indicator 1 ω := by
  classical
  let X := B.filter fun x => (2:ℝ) ^ j < D x ω
  have h1 : heavy D B j ω = X.card := heavy_eq B j ω
  have h2 : (tuples j k X).card ≤
      ((tuples j k B).filter fun f => ∀ i, (2:ℝ) ^ j < D (f i) ω).card := by
    refine Finset.card_le_card fun f hf => ?_
    obtain ⟨h3, h4⟩ := mem_tuples.mp hf
    exact Finset.mem_filter.mpr ⟨mem_tuples.mpr ⟨fun i => (Finset.mem_filter.mp (h3 i)).1, h4⟩,
      fun i => (Finset.mem_filter.mp (h3 i)).2⟩
  have h3 : ∑ f ∈ tuples j k B, {ω | ∀ i, (2:ℝ) ^ j < D (f i) ω}.indicator (1 : Ω → ℝ≥0∞) ω =
      (((tuples j k B).filter fun f => ∀ i, (2:ℝ) ^ j < D (f i) ω).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Set.indicator_apply]
    by_cases h : ∀ i, (2:ℝ) ^ j < D (f i) ω <;> simp [h]
  rw [h1, h3]
  exact_mod_cast (card_pow_le j X k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

variable [IsProbabilityMeasure μ]

/-- shell.md (12). -/
theorem IsLoose.exists_count (h : IsLoose μ D) (hD : ∀ x, Measurable (D x)) (k : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (B : Finset Site) (v : ℝ≥0∞) (j : ℕ), B.card ≤ v →
      1 ≤ v * ENNReal.ofReal (((2:ℝ) ^ j) ^ (-(9/5) : ℝ)) →
        ∫⁻ ω, heavy D B j ω ^ k ∂μ ≤ K * (v * rarity j) ^ k := by
  obtain ⟨C, hC⟩ := h k
  refine ⟨(2 * k) ^ k + 2 ^ k * C + 1, by finiteness, fun B v j hB hv => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 : rarity 0 = 1 := by simp [rarity]
    rw [h1, mul_one]
    refine (lintegral_mono fun ω => pow_le_pow_left' ((heavy_le B 0 ω).trans hB) k).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact le_mul_of_one_le_left zero_le le_add_self
  let q := ENNReal.ofReal (((2:ℝ) ^ j) ^ (-(9/5) : ℝ))
  let ρ : ℝ≥0∞ := (2 * j + 1) ^ 3
  have hρ : 1 ≤ ρ := one_le_pow₀ le_add_self
  have h2 : (2:ℝ) ≤ 2 ^ j := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hj
  have hl : Real.log ((2:ℝ) ^ j) ≤ j := by
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg j) (by linarith [Real.log_two_lt_d9])
  have hq : ENNReal.ofReal (((2:ℝ) ^ j) ^ (-(9/5 * k) : ℝ)) = q ^ k := by
    rw [← ENNReal.ofReal_pow (by positivity), ← neg_mul, Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  have hm (f : Fin k → Site) : MeasurableSet {ω | ∀ i, (2:ℝ) ^ j < D (f i) ω} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hD (f i))
  have h3 : ∫⁻ ω, heavy D B j ω ^ k ∂μ ≤ (2 * k * ρ) ^ k + 2 ^ k * (v ^ k * (C * q ^ k)) := by
    refine (lintegral_mono fun ω => heavy_pow_le B j k ω).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (Finset.measurable_fun_sum _ fun f _ => measurable_one.indicator (hm f)),
      lintegral_finsetSum _ fun f _ => measurable_one.indicator (hm f)]
    refine add_le_add le_rfl (mul_le_mul_right ?_ _)
    refine (Finset.sum_le_card_nsmul _ _ (C * q ^ k) fun f hf => ?_).trans ?_
    · rw [lintegral_indicator_one (hm f), ← hq]
      exact hC _ h2 f fun i i' hi => hl.trans ((mem_tuples.mp hf).2 i i' hi)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      calc ((tuples j k B).card : ℝ≥0∞) ≤ (B.card : ℝ≥0∞) ^ k := by
            exact_mod_cast tuples_card_le j k B
        _ ≤ v ^ k := pow_le_pow_left' hB k
  calc _ ≤ _ := h3
    _ ≤ (2 * k) ^ k * (v * (ρ * q)) ^ k + 2 ^ k * C * (v * (ρ * q)) ^ k := by
        refine add_le_add ?_ ?_
        · rw [mul_pow]
          refine mul_le_mul_right (pow_le_pow_left' ?_ k) _
          calc ρ = ρ * 1 := (mul_one ρ).symm
            _ ≤ ρ * (v * q) := mul_le_mul_right hv _
            _ = _ := by ring
        · calc _ = 2 ^ k * C * (v * (1 * q)) ^ k := by rw [one_mul, mul_pow]; ring
            _ ≤ _ := by gcongr
    _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_left le_self_add _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
