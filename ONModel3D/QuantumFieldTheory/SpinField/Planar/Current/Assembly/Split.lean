module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Result

/-!
# The splitting kernel as the current kernel

The splitting kernel at the spin-one coefficient is conformal and
conserved and has all splittings. What remains is the agreement with the
bond in words with one bond and spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open QFTInfra.Field.CorrelationFunction
open Lattice.Replace (SingleAgrees)
open SpinOne (spinOneValue)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- The splitting kernel in the unit of the four-spin function. -/
def splitKernel (K : Kernel 2) (Δ : ℝ) : Mixed := Multiple.kernel K Δ (spinOneValue (K 4) Δ)

/-- One-bond words are the only condition on the splitting kernel. -/
theorem currentKernel_of_split (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hb : SingleBox ν)
    (hA : SingleAgrees ν z (splitKernel K Δ)) : HasCurrentKernel ν z K Δ :=
  currentKernel_of_single hν hS h ht hb
    (fun n l x hx => Multiple.kernel_spin hν hS h ht _ n l x hx)
    (Primary.kernel_conformal hν hS h ht _) (Multiple.kernel_splitting hν hS h ht _)
    (Multiple.kernel_uniform hν hS h ht _)
    (fun _ l x _ i => Multiple.kernel_linear_spin K Δ _ l x i) hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
