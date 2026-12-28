module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Close.Result

/-!
# Agreement of the bond from the approximation on sparse cubes

The uniqueness of a neutral vector needs only the symmetric
approximation of exponentials on sparse cubes around a plane.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Current.Lattice.Unique (Approximates neutral_zero)
open Current.Lattice.Replace (SingleAgrees)
open Current.SpinOne (spinOneValue)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem singleAgrees_of_approximates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ)
    (hap : Approximates (Stress.Shear.Net.Window.regular hν hS h) h.reconstruction) :
    SingleAgrees ν z (Multiple.kernel K Δ (spinOneValue (K 4) Δ)) :=
  singleAgrees hν hS h ht hc fun _ _ hD => neutral_zero hν hS h ht hap hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
