module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Input
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Base

/-!
# The XY angular current from the nearest-neighbor bond

The first theorem starts from a given conformal limit. The second starts
from the model alone, where the magnetic limit with its classification
is one hypothesis. The recovery of a cube and the current kernel are
required at every such limit.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- At every given normalized conformal limit, the bond and the
antisymmetric spin pair give one current with one two-point coefficient. -/
theorem exists_lattice_current_of
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : BoundedTwist) (hc : Recovery.CubeRecovery ν S z μ)
    (hp : Assembly.HasCurrentKernel ν z K Δ) :
    ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
      IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G :=
  Assembly.current_of_parts hν hS h ht hc hp

/-- Every free critical state has a conformal magnetic limit that
classifies all competing limits. -/
def HasMagneticLimit : Prop :=
  ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
    IsFreeBoundaryState betaChi ν → IsRawField S →
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ

/-- One cube is recovered from magnetic records at every conformal limit. -/
def RecoversCube : Prop :=
  ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
    IsFreeBoundaryState betaChi ν → IsRawField S →
    IsConformalScalingLimit ν S z μ M W K Δ → Recovery.CubeRecovery ν S z μ

/-- The current kernel exists at every conformal limit. -/
def HasEveryKernel : Prop :=
  ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
    IsFreeBoundaryState betaChi ν → IsRawField S →
    IsConformalScalingLimit ν S z μ M W K Δ → Assembly.HasCurrentKernel ν z K Δ

/-- Starting from the model alone, the free state, the normalized
magnetic CFT, its classification of all competing limits and the current
arise together. No assumption on the stress tensor is made. -/
theorem exists_critical_xy_current_of (hm : HasMagneticLimit) (ht : BoundedTwist)
    (hq : RecoversCube) (hp : HasEveryKernel) :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
          IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G := by
  obtain ⟨hβ, ν, S, hν, hS⟩ := ConformalFieldTheory.raw_input
  obtain ⟨z, μ, M, W, K, Δ, h, hc⟩ := hm ν S hν hS
  exact ⟨hβ, ν, S, hν, hS, z, μ, M, W, K, Δ, h, hc,
    exists_lattice_current_of ν S hν hS z μ M W K Δ h ht
      (hq ν S z μ M W K Δ hν hS h) (hp ν S z μ M W K Δ hν hS h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice
end
