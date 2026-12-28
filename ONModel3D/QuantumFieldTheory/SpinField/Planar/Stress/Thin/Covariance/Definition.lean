module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMirror

/-! # Radial covariance of the limiting pin field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation

/-- The kernel acts on all compact test pairs, including overlapping supports. -/
structure Radial (μ : FieldLaw 1) (C : ℝ → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  continuous : ContinuousOn C (Set.Ioi 0)
  bound : ∀ r, 0 < r → 0 ≤ C r ∧ C r ≤ B / r
  pair : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂μ.toMeasure) =
      ∫ p : Point 2 × Point 2, f p.1 * g p.2 * C (Interaction.radius (p.2 - p.1))

/-- Reflection positivity on the open half-space at finitely many points. -/
def Axis (C : ℝ → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (u : I → Point 2), (∀ i, 0 < u i 0) → ∀ c : I → ℝ,
    0 ≤ ∑ i, ∑ j, c i * c j *
      C (Interaction.radius (u i - OrderedPhase.planeFlip 0 (u j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
