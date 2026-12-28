module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Criterion
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import ONModel3D.StatisticalMechanics.Cylinder

/-! The magnetic and stress constructions must use the very same field,
joint reconstruction, kernels and unit. The lattice witnesses include
the original calibration as well as both limiting constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory
open ConformalFieldTheory

/-- Uniqueness for a single real probe and a single locally inverting
subsequence suffice for the magnetic part of the joint assertion. -/
theorem assemble (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (hp : p ≠ 0) (hu : ∃ η, clusterLaws ν S p = {η})
    (hi : HasPatch ν S)
    (lattice : ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (_hν : IsFreeBoundaryState betaChi ν) (_hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (_h : IsConformalScalingLimit ν S z μ M W K Δ),
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
      (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
        HasConstantNormalization ν S z Δ B G T D l) :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
          (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨z, μ, M, W, K, Δ, h, u⟩ := (criterion hν hS p hp).mpr ⟨hu, hi⟩
  exact ⟨raw_input.1, ν, S, hν, hS, z, μ, M, W, K, Δ, h, u,
    lattice ν S hν hS z μ M W K Δ h⟩

/-- Conversely, the magnetic assertion extracted from any such joint
construction holds for every admissible free state and raw field. -/
theorem magnetic_of_joint (total :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
          (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l) (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ := by
  obtain ⟨_, ρ, F, hρ, hF, z, μ, M, W, K, Δ, h, u, _⟩ := total
  have hνρ := StatisticalMechanics.free_unique hν hρ
  have hSF : S = F := (IsLatticeField.eq_latticeField hS).trans
    (IsLatticeField.eq_latticeField hF).symm
  subst ρ
  subst F
  exact ⟨z, μ, M, W, K, Δ, h, u⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
