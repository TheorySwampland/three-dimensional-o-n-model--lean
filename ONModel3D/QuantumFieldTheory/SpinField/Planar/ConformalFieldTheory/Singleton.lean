module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Existence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Result

/-! A conformal inversion patch exists at the critical state. Hence the
classified magnetic limit, the calibrated stress tensor and the angular
current all follow once one probe has a single cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

namespace ConformalFieldTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
include hν hS hp

/-- One singleton cluster set gives the conformal limit with the
classification of all competing limits. -/
theorem magnetic_iff_singleton :
    (∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ) ↔
      ∃ η, clusterLaws ν S p = {η} :=
  (criterion hν hS p hp).trans
    (and_iff_left (Equator.Rigid.Special.Axis.MagneticNet.critical_patch hν hS hp))

/-- The full calibrated result has the same single remaining input. -/
theorem critical_iff_singleton :
    Stress.Fixed.Construction.CriticalXYCFT ↔ ∃ η, clusterLaws ν S p = {η} :=
  (Stress.Fixed.Construction.critical_iff_legacy hν hS).trans (magnetic_iff_singleton hν hS hp)

end ConformalFieldTheory

/-- Uniqueness of the cluster law for some nonzero probe of every free
critical state supplies the input of the current theorem. -/
theorem Current.Lattice.HasMagneticLimit.of_singleton
    (h : ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν → IsRawField S →
        ∃ p : RealTest, p ≠ 0 ∧ ∃ η, clusterLaws ν S p = {η}) :
    Current.Lattice.HasMagneticLimit := fun ν S hν hS => by
  obtain ⟨p, hp, hu⟩ := h ν S hν hS
  exact (ConformalFieldTheory.magnetic_iff_singleton hν hS hp).mpr hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
end
