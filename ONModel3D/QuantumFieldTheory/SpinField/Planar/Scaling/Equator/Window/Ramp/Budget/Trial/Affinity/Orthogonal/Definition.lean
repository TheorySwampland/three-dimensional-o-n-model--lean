module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude

/-! Horizontal and vertical sign sums with a common amplitude table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal

open MeasureTheory Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def pair (p q : E → V → ℕ) (X B : Coupling V E) (l k : V → ℕ) : ℝ :=
  ∫ u, numerator Finset.univ p (X u) l * numerator Finset.univ q (B (otherBlock u)) k
    ∂Measure.pi fun _ => amplitudePrior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
end
