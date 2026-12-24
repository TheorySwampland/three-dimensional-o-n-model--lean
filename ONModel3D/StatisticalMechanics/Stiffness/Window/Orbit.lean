module

public import ONModel3D.StatisticalMechanics.Stiffness.Window.Load

/-! The average of a law on a finite quotient over all translations. It is
stationary, and its expectation is the mean over the positions of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter MeasureTheory PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

/-- The mean of the translates of a law on the quotient. -/
def orbitMean (ρ : ProbabilityMeasure (PeriodicConfig N T)) :
    ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(Fintype.card T : ℝ≥0∞)⁻¹ • ∑ t : T, ρ.toMeasure.map (torusShift t), by
    constructor
    have h (t : T) : ρ.toMeasure.map (torusShift t) Set.univ = 1 := by
      rw [Measure.map_apply (continuous_torusShift N t).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    simp [h, ENNReal.inv_mul_cancel]⟩

theorem integral_orbitMean (ρ : ProbabilityMeasure (PeriodicConfig N T))
    {F : PeriodicConfig N T → ℝ} (hF : Continuous F) :
    (∫ η, F η ∂(orbitMean ρ).toMeasure) =
      (Fintype.card T : ℝ)⁻¹ * ∑ t : T, ∫ η, F (torusShift t η) ∂ρ.toMeasure := by
  have hm (t : T) := (continuous_torusShift N t).measurable
  have hi (t : T) : Integrable F (ρ.toMeasure.map (torusShift t)) := by
    rw [integrable_map_measure hF.aestronglyMeasurable (hm t).aemeasurable]
    exact integrable_torus ρ (hF.comp (continuous_torusShift N t))
  change (∫ η, F η ∂((Fintype.card T : ℝ≥0∞)⁻¹ • ∑ t : T, ρ.toMeasure.map (torusShift t))) = _
  rw [integral_smul_measure, integral_finsetSum_measure fun t _ => hi t, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun t _ =>
    integral_map (hm t).aemeasurable hF.aestronglyMeasurable)

theorem stationary_orbitMean (ρ : ProbabilityMeasure (PeriodicConfig N T)) :
    StationaryPeriod (orbitMean ρ) := by
  intro a
  refine ⟨(continuous_torusShift N a).measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_torusShift N a).measurable.aemeasurable
    F.continuous.aestronglyMeasurable, integral_orbitMean ρ F.continuous,
    integral_orbitMean ρ (F := fun η => F (torusShift a η))
      (F.continuous.comp (continuous_torusShift N a))]
  have he (t : T) (η : PeriodicConfig N T) :
      torusShift a (torusShift t η) = torusShift (t + a) η := by
    funext x
    simp only [torusShift, add_assoc]
  simp only [he]
  exact congrArg _ (Equiv.sum_comp (Equiv.addRight a) fun t =>
    ∫ η, F (torusShift t η) ∂ρ.toMeasure)

/-- The averaged law read on the lattice. -/
def orbitState (p : Site →+ T) (ρ : ProbabilityMeasure (PeriodicConfig N T)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  periodLaw p (orbitMean ρ)

theorem stationary_orbitState (p : Site →+ T) (ρ : ProbabilityMeasure (PeriodicConfig N T)) :
    IsTranslationInvariant (orbitState p ρ) :=
  stationary_periodLaw p (stationary_orbitMean ρ)

theorem integral_orbitState (p : Site →+ T) (ρ : ProbabilityMeasure (PeriodicConfig N T))
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(orbitState p ρ).toMeasure) = (Fintype.card T : ℝ)⁻¹ *
      ∑ t : T, ∫ η, F (extendPeriod p (torusShift t η)) ∂ρ.toMeasure := by
  rw [orbitState, integral_periodLaw p _ hF,
    integral_orbitMean ρ (F := fun η => F (extendPeriod p η))
      (hF.comp (continuous_extendPeriod N p))]

theorem sum_integral_shift (p : Site →+ T) (ρ : ProbabilityMeasure (PeriodicConfig N T))
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∑ t : T, ∫ η, F (extendPeriod p (torusShift t η)) ∂ρ.toMeasure) =
      Fintype.card T * ∫ σ, F σ ∂(orbitState p ρ).toMeasure := by
  rw [integral_orbitState p ρ hF, mul_inv_cancel_left₀
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := T)))]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
