module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Definition

/-! # Power estimates for the response to one and two distant sources -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open StatisticalMechanics

/-- Strict power estimate at a single end. The other end may be any
finite subset of the exterior of the given cube. -/
def PowerOne (σ C K : ℝ) : Prop :=
  ∀ (s R : ℕ), 1 ≤ s → K * s ≤ R → ∀ (c : Site) (Λ S T : Finset Site),
    (∀ x ∈ S, ‖x-c‖ ≤ (s:ℝ)) → (∀ x ∈ T, (R:ℝ) ≤ ‖x-c‖) →
    Angle.UniformCross Λ S T (C * ((s:ℝ)/R)^σ)

/-- Strict power estimate at both ends with the same exponent. -/
def PowerCross (σ C K : ℝ) : Prop :=
  ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → ∀ c d : Site, K * max (s:ℝ) t ≤ dist c d →
    ∀ Λ S T : Finset Site, S ⊆ move c (box s) → T ⊆ move d (box t) →
    Angle.UniformCross Λ S T (C * ((s:ℝ)/dist c d)^σ * ((t:ℝ)/dist c d)^σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
