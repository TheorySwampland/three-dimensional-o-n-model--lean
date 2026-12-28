module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Zero

/-! External dummy coordinates can be removed at a fixed output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

theorem post_zero_coordinates {I : Type} [Fintype I] (ν : Mesh.Grid.Law)
    (S : I × Fin 2 → Observable) (_hS : ∀ u, Measurable (S u)) (y z : I × Fin 2 → ℝ)
    (h : ∀ u, y u = z u ∨ S u = 0) :
    Heat.post ν.toMeasure (table S) 1 y = Heat.post ν.toMeasure (table S) 1 z :=
  Precision.post_eq_zero ν S y z h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
