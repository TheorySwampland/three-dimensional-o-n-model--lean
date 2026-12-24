module

public import ONModel3D.Definition.HomogeneousField

/-!
# Selection of pure phases by a homogeneous field
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

variable {N : ℕ+}

/-- One family connects the positive-field thermodynamic limit to the exposed
zero-field phase, also under simultaneous changes of temperature and direction. -/
structure SelectsPhases (ν : StateFamily N) : Prop where
  /-- Exactly one translation-invariant Gibbs law at fixed positive field. -/
  positive : ∀ β : ℝ, 0 < β → ∀ e : Spin N, ∀ h : ℝ, 0 < h →
    ∀ μ, IsTranslationInvariant μ ∧ IsFieldGibbs β e h μ ↔ μ = ν β e h
  /-- Extremality uses the entire set of Gibbs laws at that field. -/
  pure : ∀ β : ℝ, 0 < β → ∀ e : Spin N, ∀ h : ℝ, 0 < h →
    (ν β e h).toMeasure ∈ Set.extremePoints ℝ≥0
      ((fun μ : ProbabilityMeasure (SpinConfiguration N) => μ.toMeasure) ''
        {μ | IsFieldGibbs β e h μ})
  /-- Free finite regions select this law with the field held fixed. -/
  free : ∀ β : ℝ, 0 < β → ∀ e : Spin N, ∀ h : ℝ, 0 < h →
    IsFieldFreeLimit β e h (ν β e h)
  /-- The transverse estimate holds in that same state. -/
  transverse : ∀ β : ℝ, 0 < β → ∀ e : Spin N, ∀ h : ℝ, 0 < h →
    HasTransverseDecay e (ν β e h)
  /-- After removal of the field the mean has maximal length in direction `e`. -/
  zero : ∀ β : ℝ, 0 < β → ∀ e : Spin N, ∀ μ,
    IsTranslationInvariant μ ∧ IsGibbsState β μ ∧
      magnetization μ = spontaneousMagnetization N β • e.val ↔ μ = ν β e 0
  /-- Purity persists at zero field. -/
  pure_zero : ∀ β : ℝ, 0 < β → ∀ e : Spin N, IsPureGibbsState β (ν β e 0)
  /-- Weak continuity at the zero-field face from nonnegative field strengths. -/
  removal : ∀ β : ℝ, 0 < β → ∀ e : Spin N,
    ContinuousWithinAt (fun z : ℝ × Spin N × ℝ => ν z.1 z.2.1 z.2.2)
      {z | 0 ≤ z.2.2} (β, e, 0)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
