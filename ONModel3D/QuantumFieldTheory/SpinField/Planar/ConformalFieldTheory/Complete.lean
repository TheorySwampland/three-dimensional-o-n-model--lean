module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import ONModel3D.StatisticalMechanics.Cylinder

/-! The calibrated XY conclusion is equivalent to the classified magnetic
limit for any one admissible pair of free state and raw lattice field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling Scaling.Uniqueness MeasureTheory
open ConformalFieldTheory

/-- The magnetic field and the lattice stress share one normalization,
one joint reconstruction and one family of separated kernels. -/
@[expose] def CriticalXYCFT : Prop :=
  0 < betaChi ∧
  ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
    IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      Planar.Joint.Limit ν S z μ M W K Δ ∧ Planar.Joint.Classification ν S z μ W Δ ∧
      ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
        (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
          HasConstantNormalization ν S z Δ B G T D l

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
include hν hS

/-- The calibration uses the supplied magnetic witnesses. In the reverse
direction, uniqueness of the free state and raw field identifies the input. -/
theorem critical_iff_joint :
    CriticalXYCFT ↔
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        Planar.Joint.Limit ν S z μ M W K Δ ∧ Planar.Joint.Classification ν S z μ W Δ := by
  constructor
  · rintro ⟨_, ρ, F, hρ, hF, z, μ, M, W, K, Δ, h, u, _⟩
    have hνρ := StatisticalMechanics.free_unique hν hρ
    have hSF : S = F := (IsLatticeField.eq_latticeField hS).trans
      (IsLatticeField.eq_latticeField hF).symm
    subst ρ
    subst F
    exact ⟨z, μ, M, W, K, Δ, h, u⟩
  · rintro ⟨z, μ, M, W, K, Δ, h, u⟩
    exact ⟨raw_input.1, ν, S, hν, hS, z, μ, M, W, K, Δ, h, u,
      exists_constant_normalization_of_joint ν S hν hS z μ M W K Δ h⟩

/-- Translate the reconstruction and its classification together. -/
theorem critical_iff_legacy :
    CriticalXYCFT ↔
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ := by
  rw [critical_iff_joint hν hS]
  constructor
  · rintro ⟨z, μ, M, W, K, Δ, h, u⟩
    exact ⟨z, μ, M, W, K, Δ, h.legacy, u.legacy⟩
  · rintro ⟨z, μ, M, W, K, Δ, h, u⟩
    exact ⟨z, μ, M, W, K, Δ, Planar.Joint.Limit.of_legacy h,
      Planar.Joint.Classification.of_legacy u⟩

/-- One nonzero probe and one inversion patch characterize the full
calibrated result, including the two limiting lattice constants. -/
theorem critical_iff_probe (p : RealTest) (hp : p ≠ 0) :
    CriticalXYCFT ↔ (∃ η, clusterLaws ν S p = {η}) ∧ HasPatch ν S :=
  (critical_iff_legacy hν hS).trans (criterion hν hS p hp)

/-- The magnetic window and the energy-three test already suffice for
the stress calibration on the selected magnetic limit. -/
theorem critical_of_cubic {p : RealTest} (hp : p ≠ 0)
    {F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber}
    (h : CubicInput ν S p hS F) : CriticalXYCFT :=
  (critical_iff_legacy hν hS).mpr (of_cubic hν hp h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
