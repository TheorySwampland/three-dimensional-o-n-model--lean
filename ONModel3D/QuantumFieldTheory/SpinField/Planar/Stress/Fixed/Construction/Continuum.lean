module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward

/-!
# From lattice readings to the stress tensor on the given field

All continuum quantities are evaluated on the reference kernel and
the signed magnetic insertion. The function used to specify convergence
of the readings does not enter the answer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

/-- The zero-order readings determine every stress correlation off the
diagonals and the insertion on overlapping magnetic windows. -/
theorem BasicValue.tensor (hv : BasicValue ν Δ B z D (correlations G))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hl : LatticeCenterTail ν Δ B z D)
    (hang : Inversion.Angular (referenceKernel ν Δ B z D) Δ)
    (hq : WardFlux.HasBoundaryLimit (referenceKernel ν Δ B z D) K Δ)
    (hsmall : WardSmallInsertion Δ (magneticInsertion K Δ B)) :
    IsConformalStressTensor μ K Δ B (referenceKernel ν Δ B z D) (magneticInsertion K Δ B) := by
  have hg := hv.reference
  have hs := hv.splitting hν hS h hD
  have hm := hg.magnetization (spinKernelLimit_of_conformal hν hS h)
  have hc := Inversion.isConformal_of_angular hν hS h hm
    (hg.smooth_of_reflection (Threshold.reflected hν).1)
    hg.permutation (hg.positive hν) hg.polarized hs hang
  have ht := hl.continuum hν hS h hD hm
  have hi := ht.insertion hν hS h hm hc hs
  have hw := ward_of_boundary_limit h hc hs (hs.bound hc) hi ht.strainTail hq hsmall
  exact tensor_of_splitting h hm hc hs hi hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
