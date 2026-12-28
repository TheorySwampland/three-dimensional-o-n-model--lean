module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Existence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! A fixed lattice template for the continuum stress tensor.
Both measured factors converge, and replacing them by the limits
retains the same correlations and contact terms. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- For all sufficiently large reference radii the calibration is
uniform in the choice of continuum stress representative. -/
theorem calibrations {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ (D : Calibration) (l : Part → ℝ), D.base = base ∧
        ∀ B G T, IsConformalStressTensor μ K Δ B G T →
          IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l :=
  calibrations_of_average hν hS h (Equator.Window.Ramp.Shell.average_free hν)
    (Equator.Window.Ramp.Shell.nine_free hν)

/-- Use a constant limiting factor on each cubic summand. -/
theorem exists_constant_normalization
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
      (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
        HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨B,G,T,ht⟩ := Continuum.exists_stress_tensor ν S hν hS z μ M W K Δ h
  obtain ⟨R,hR⟩ := calibrations hν hS h
  obtain ⟨D,l,_,hD⟩ := hR (fun _ => R) (fun _ => le_rfl)
  exact ⟨B,G,T,D,l,hD B G T ht⟩

/-- The same template with its measured calibration realizes the
stress tensor on every vanishing sequence of spacings. -/
theorem exists_lattice_stress_tensor
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration),
      IsLatticeStressTensor ν S z μ K Δ B G T D := by
  obtain ⟨B,G,T,D,_,hD,_⟩ := exists_constant_normalization ν S hν hS z μ M W K Δ h
  exact ⟨B,G,T,D,hD⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
