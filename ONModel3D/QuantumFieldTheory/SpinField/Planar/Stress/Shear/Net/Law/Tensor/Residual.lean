module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Tensor.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

/-! Strict susceptibility growth follows from the specified conformal
limit. The only information estimates here are on the critical free
state and its finite report experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian Scaling.Equator.Window
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem tensor_of_residual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (ha : Ramp.Shell.Average ν) (hr : Root.Block.ResidualFamily ν) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) := by
  obtain ⟨η,L,hη,hL,hg⟩ := Displacement.strict_regular hν hS h
  exact tensor_of_standard hν hS h ht
    (Root.Block.localEstimate_of_regular hν hη hL hg ha hr)

theorem tensor_of_shell (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (hs : Ramp.Shell.Input ν) (hr : Root.Block.ResidualFamily ν) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) :=
  tensor_of_residual hν hS h ht (Ramp.Shell.average hs) hr

theorem tensor_of_average (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (ha : Ramp.Shell.Average ν) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) := by
  obtain ⟨η,L,hη,hL,hg⟩ := Displacement.strict_regular hν hS h
  exact tensor_of_residual hν hS h ht ha
    (Root.Pulse.residualFamily_regular hν ht hη hL hg (Root.Pulse.residualSplit hν))

theorem tensor_of_input (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (ht : Current.BoundedTwist)
    (hs : Ramp.Shell.Input ν) :
    let B := sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) :=
  tensor_of_average hν hS h ht (Ramp.Shell.average hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
