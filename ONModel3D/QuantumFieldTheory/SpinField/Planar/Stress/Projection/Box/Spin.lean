module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition

/-!
# One-spin prediction at a fixed positive physical distance

Every magnetic leg carries the deterministic unit at the current mesh.
The constant may depend on the limiting physical shell radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Uniform first-moment control at a positive physical distance. -/
def SpinPrediction (z : Spacing → Spacing) : Prop :=
  ∀ (a : ℕ → Spacing) (p : ℕ → ℕ) (ρ : ℝ), Vanishing a → 0 < ρ →
    Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ i : Fin 2,
      prediction (fun σ => (z (a k)).val * (σ 0).val i) (p k) ≤ C

/-- A bound on the unnormalized one-spin prediction, stated in units
of the root-mean-square magnetization of a box. -/
def OneArmPrediction (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 2,
    prediction (fun σ => (σ 0).val i) r ≤ A * Real.sqrt (boxSum ν r / (r : ℝ) ^ 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
