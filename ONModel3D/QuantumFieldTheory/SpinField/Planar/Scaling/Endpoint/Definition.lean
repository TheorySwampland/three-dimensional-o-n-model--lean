module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Geometry
public import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! The six mirror contributions to the susceptibility lower bound
of sector/fold.md (1). The interior cube has radius R, so its faces
are at coordinate ±(R+1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open Filter MeasureTheory NonGaussian Bridge.Prediction
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open StatisticalMechanics.Directional (adjacent)

/-- Reflection in one of the six bounding planes. -/
def mirror (R : ℕ) (e : Side) : Site → Site :=
  axisReflection e.1 (2 * level 0 R e)

/-- The overall constant absorbs the fixed coupling and the two independent
copies of each face. No bound at small radii is required. -/
def FoldBound (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
    1 ≤ C * ∑ e : Side, (twoPoint ν (mirror R e 0) +
      ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (twoPoint ν x - twoPoint ν (mirror R e x)) * twoPoint ν (mirror R e y - y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
