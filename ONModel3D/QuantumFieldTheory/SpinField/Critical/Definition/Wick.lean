module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.OsterwalderSchrader
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wightman
public import QFTInfra.WickRotationReconstruction.Definition

/-! Wick rotation of mixed moments of real scalar fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open QFTInfra.WickRotationReconstruction

open QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open MeasureTheory

/-- A common kernel for the two signatures at each order and component word.
The Euclidean moments are tested away from contact terms, while the boundary
value is required on the entire Schwartz space in every forward direction. -/
def IsJointWickPair {N : ℕ+} (S : MomentFamily N)
    (W : JointDistribution 2 (Fin N)) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin N), ∃ F : ComplexConfig 2 n → ℂ,
    DifferentiableOn ℂ F (forwardTube 2 n) ∧
    (∀ K : Set (Config 2 n), IsCompact K → K ⊆ {y | ForwardDirection y} →
      ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ x y : Config 2 n, y ∈ K →
        ‖F (approach x y 1)‖ ≤ C * (1 + ‖x‖) ^ p) ∧
    HasBoundaryValue F (W n l) ∧
    ∀ f : ZeroTest 2 n,
      Integrable (fun x => F (wickRotate x) * f.val x) ∧
      S n l f.val = ∫ x : Config 2 n, F (wickRotate x) * f.val x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
