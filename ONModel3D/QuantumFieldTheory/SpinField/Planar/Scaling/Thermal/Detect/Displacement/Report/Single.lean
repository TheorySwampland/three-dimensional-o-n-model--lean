module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Regularize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Signal

/-!
# An exterior magnetic report for the single-box prediction
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

variable {C : ℝ} {m : ℕ}

/-- Uniform approximation in the full lattice state. First fix a
precision. The number of rows, the coefficient bound and the noise law
are common to all sufficiently large boxes and all unit tests. -/
def SingleBox (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (m : ℕ) (C : ℝ) (noise : ProbabilityMeasure ℝ),
    0 < C ∧ noise.toMeasure ≪ volume ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
      Measurable X → DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
      ∃ (W : Window ν C m r) (q : (Fin m → ℝ) → ℝ), Gap.Report.Test q 1 ∧
        (∫ σ, |wall β (2*r) X σ - W.value noise q σ| ^ 2 ∂ν.toMeasure) ≤ d ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
