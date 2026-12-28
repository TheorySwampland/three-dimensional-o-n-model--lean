module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition

/-!
# The chain on a Gaussian report table

The local derivative arrays are the first three score cumulants.
This definition evaluates all directions in units of the net spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

namespace Table

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def ofPosterior (x : I → Point 2) (ν : ProbabilityMeasure Ω)
    (S : I × Fin 2 → Ω → ℝ) (V : I → Label → Fin 2 → Ω → ℝ)
    (y : I × Fin 2 → ℝ) : Table I where
  pos := x
  one i a := posterior ν S y (score S V y i a)
  pair i j a b := mixed ν S V y 2 ![i, j] ![a, b]
  triple i j k a b c := mixed ν S V y 3 ![i, j, k] ![a, b, c]
  swap i j a b := by
    simp [mixed, mul_comm]
  exchange i j k a b c := by
    simp [mixed, mul_comm, mul_left_comm, mul_assoc]
    ring
  cycle i j k a b c := by
    simp [mixed, mul_comm, mul_left_comm, mul_assoc]
    ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
