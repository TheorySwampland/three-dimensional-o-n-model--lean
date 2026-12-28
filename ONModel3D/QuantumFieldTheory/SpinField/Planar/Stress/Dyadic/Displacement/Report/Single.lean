module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Signal

/-!
# An exterior magnetic report for the single-box prediction
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

/-- The location and the normalization of every reported component. -/
structure Window (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ)
    (m r : ℕ) where
  color : Fin m → Fin 2
  weight : Fin m → Site → ℝ
  support : ∀ j x, x ∉ box (3*r) \ box (2*r-1) → weight j x = 0
  bound : ∀ j x, |weight j x| ≤ C / Fold.scale ν (3*r)

variable {C : ℝ} {m : ℕ}

def Window.signal (W : Window ν C m r) (σ : SpinConfiguration 2) : Fin m → ℝ :=
  fun j => Signal.field (box (3*r)) (W.weight j) (W.color j) σ

def Window.value (W : Window ν C m r) (noise : ProbabilityMeasure ℝ)
    (q : (Fin m → ℝ) → ℝ) : Observable :=
  Gap.Report.smooth noise q ∘ W.signal

/-- Uniform approximation in the full lattice state. First fix a
precision. The number of rows, the coefficient bound and the noise law
are common to all sufficiently large boxes and all unit tests. -/
def SingleBox (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (m : ℕ) (C : ℝ) (noise : ProbabilityMeasure ℝ),
    0 < C ∧ noise.toMeasure ≪ volume ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
      Measurable X → DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
      ∃ (W : Window ν C m r) (q : (Fin m → ℝ) → ℝ), Gap.Report.Test q 1 ∧
        (∫ σ, |wall (2*r) X σ - W.value noise q σ| ^ 2 ∂ν.toMeasure) ≤ d ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
