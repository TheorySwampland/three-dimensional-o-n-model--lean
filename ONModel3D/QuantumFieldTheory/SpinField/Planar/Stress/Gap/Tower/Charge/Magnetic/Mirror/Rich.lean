module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Definition

/-! # Negative spectator approximation on every reflecting plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

def Rich {ι : Type} (H : PointSource.Collection ι) (σ : Fin 2 → ι)
    (τ : Fin 3 × Fin 3 → ι) : Prop :=
  ∀ {ρ : ℝ} (w : Word ι ρ) {ε : ℝ}, 0 < ε →
    ∃ (N : ℕ) (c : Fin N → ℝ) (u : Fin N → Word (Fin 2) ρ), Approx H w ε c u σ τ

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
