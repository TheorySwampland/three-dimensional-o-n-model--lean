module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Nonzero.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds

/-! A fixed physical report spacing suffices for the two-window magnetic
detector. Its error bound uses only the same two local gains as the
vanishing-spacing construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction (Kernel)
open Displacement


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {U : Network}
    {A ε₁ ε₂ D₁ D₂ : ℝ}

/-- The error may depend on the test. The same coefficient and exponent
are valid for all sufficiently small positive report spacings. -/
theorem Expansion.bound (he : Expansion ν z U A) (hQ : Moment ν U A)
    (hA : 1 < A) (hν : IsFreeBoundaryState betaChi ν)
    (htw : Current.BoundedTwist) (hdet : Shell.Detects ν)
    (ho : OddGain ν ε₁ D₁) (hv : EvenGain ν ε₂ D₂)
    (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (hd₁ : 0 < D₁) (hd₂ : 0 < D₂)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Bound ν z μ U A := by
  intro u
  have hu := he.smoothed hν (wall_of_twist hν htw) (spin_of_twist hν hS h htw)
    hA htw hdet ho hv h₁ h₂ hd₁ hd₂ u
  have hr := hQ.response_error hν hS h.convergence u
  have ht := variation_error hν hS h.convergence u
  have hd := (Classical.choice (Cell.exists_buffer u)).tendsto_translation hS h.convergence
    (spinKernelLimit_of_conformal hν hS h 2)
  change Error (fun r n => Cell.response ν z (Mesh.physical U (fun _ => r) A) n u -
    magneticReading μ u)
  exact (((hu.sub hr).add ht).add (Error.of_tendsto hd)).congr fun r n => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
