module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Closure

/-!
# Calibration from the magnetic spin-two gap

All tests here are ordinary magnetic words at a single shrinking mesh.
The unseen part needs a prediction closure statement only at degree
three. The first template wall and the growing support comparison use
the same lattice predictions as the final calibration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

/-- A common positive exponent works simultaneously for both parts. -/
theorem comparison_of_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T)
    (hc : PredictionComparison IsBoundedObservable) (hi : ∀ c, Shell.Initial Δ B z c)
    (hcl : ∀ c, Gap.ClosedAt ν (Gap.magneticTests z) c 3)
    (hv : ∀ c, ∃ p, 3 < p ∧ Gap.Visible ν z G c p) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ η →
      (∃ C : ℝ, ∀ c, FiniteComparison ν Δ c ε C) ∧ ∀ c, MeterBound ν Δ c ε :=
  comparison_of_cubic_closure hc hcl fun c =>
    Gap.identified_of_visible hν hS h hT hc (hi c) (hcl c) (hv c)

/-- The fixed calibration and all moving comparisons follow for the
same parameters as the specified continuum field. -/
theorem calibration_of_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T)
    (hc : PredictionComparison IsBoundedObservable) (hi : ∀ c, Shell.Initial Δ B z c)
    (hcl : ∀ c, Gap.ClosedAt ν (Gap.magneticTests z) c 3)
    (hv : ∀ c, ∃ p, 3 < p ∧ Gap.Visible ν z G c p) :
    ∃ ε C F : ℝ, 0 < ε ∧ (∀ c, FiniteComparison ν Δ c ε C) ∧
      (∀ c, MeterBound ν Δ c ε) ∧ (∀ c, TemplateStart ν Δ B z c ε F) ∧
      (∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
        ∃ D, D.base = base ∧ Calibrated ν Δ B z D) ∧
      ∀ D, Calibrated ν Δ B z D → ∀ c, MovingComparison ν Δ B z D c ε (ε / 2) :=
  calibration_of_cubic_closure hν hS h (hT.magnetization 4) hT.splitting hT.threePoint
    hc hi hcl fun c => Gap.identified_of_visible hν hS h hT hc (hi c) (hcl c) (hv c)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
