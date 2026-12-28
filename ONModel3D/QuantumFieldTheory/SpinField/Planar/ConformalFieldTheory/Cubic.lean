module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Cubic

/-! Magnetic uniqueness, the full conformal law and the calibrated
joint result from one magnetic spectral window. All the inputs refer
to the same original lattice normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

open MeasureTheory QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling Scaling.Uniqueness

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S}
    {F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber}

theorem ConformalFieldTheory.of_cubic (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : CubicInput ν S p hS F) :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ :=
  (ConformalFieldTheory.recovered_iff hν hp h.thermal.bond).mpr (h.singleton hν hp p hp)

namespace Stress.Fixed.Construction

theorem joint_of_cubic (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : CubicInput ν S p hS F) (ht : StressReadings ν S) :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
          (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨z,μ,M,W,K,Δ,hc,hu⟩ := ConformalFieldTheory.of_cubic hν hp h
  obtain ⟨ha,_,hq⟩ := ht z μ M W K Δ hc hu
  exact ⟨ConformalFieldTheory.raw_input.1,ν,S,hν,hS,z,μ,M,W,K,Δ,hc,hu,
    constant_of_magnetic_comparison hν hS hc h.thermal.heated.twist ha hq⟩

end Stress.Fixed.Construction
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
