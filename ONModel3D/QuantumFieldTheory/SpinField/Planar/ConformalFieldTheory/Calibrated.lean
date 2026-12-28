module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

/-! Select one free state, probe and reconstruction. Both microscopic
response tests may depend on the normalized magnetic limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open MeasureTheory QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling Scaling.Uniqueness
open ConformalFieldTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S}
    {F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber}

/-- Both stress inputs are tested in the unit of the same magnetic kernel. -/
@[expose] def StressReadings (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) : Prop :=
  ∀ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
    IsConformalScalingLimit ν S z μ M W K Δ → ClassifiesScalingLimits ν S z μ W Δ →
      MagneticComparison ν z K Δ ∧ ∃ Q, CellResponse ν z Q

theorem calibrated_of_selection (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : SelectionInput ν S p hS F) (ht : StressReadings ν S) :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
      ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
        (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
          HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨z, μ, M, W, K, Δ, hc, hu⟩ := of_selection hν hp h
  obtain ⟨ha, _, hq⟩ := ht z μ M W K Δ hc hu
  exact ⟨z, μ, M, W, K, Δ, hc, hu,
    constant_of_magnetic_comparison hν hS hc h.thermal.heated.twist ha hq⟩

/-- A single choice of state, raw field and nonzero probe suffices.
The stress has both the finite lattice template and its two constants. -/
theorem joint_of_selection (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : SelectionInput ν S p hS F) (ht : StressReadings ν S) :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
          (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l := by
  exact ⟨raw_input.1, ν, S, hν, hS, calibrated_of_selection hν hp h ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
