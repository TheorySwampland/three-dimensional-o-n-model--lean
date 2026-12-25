module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.SharpProfile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Even
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Observable

/-! Limits of the long-wave fluctuation of one zero-magnetization state in an
arbitrary sequence of normalizations, as needed for the one-step flat limits of
large-charge/exponent.md. The spectrum of such a limit is compared with a
monotone axial profile instead of an exact inverse square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory Set QFTInfra.Foundation
open Critical (RealTest windowTransform)
open Spectral (oneNorm)
open QFTModel.ONModel3D.StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+}

/-- The factor `s k` is free and may tend to infinity. -/
structure ScaledLimit (ν : ProbabilityMeasure (SpinConfiguration N)) (s : ℕ → ℝ)
    (R : ℕ → Scale) (μ : FieldLaw N) : Prop where
  reflected : IsReflectionPositiveState ν.toMeasure
  centered : magnetization ν = 0
  grows : Tendsto R atTop atTop
  limit : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation 0 (R k) σ)) μ

/-- A spectral density between two values of one axial profile. -/
structure ContinuumProfile (μ : FieldLaw N) (b : SpinSpace N) (B : ℝ → ℝ)
    (u : Point 2 → ℝ) : Prop where
  nonneg : ∀ t : ℝ, 0 < t → 0 ≤ B t
  decreasing : AntitoneOn B (Ioi 0)
  weighted : MonotoneOn (fun t => t ^ 2 * B t) (Ioi 0)
  measurable : AEStronglyMeasurable u volume
  bound : ∀ᵐ q ∂(volume : Measure (Point 2)), B (oneNorm q) ≤ u q ∧ u q ≤ B ‖q‖
  integrable : ∀ f : RealTest, HasCompactSupport (⇑f) →
    Integrable (fun q => u q * ‖windowTransform f q‖ ^ 2)
  variance : ∀ f : RealTest, HasCompactSupport (⇑f) →
    (∫ ω, (ω (directionTest b f)) ^ 2 ∂μ.toMeasure) = ∫ q, u q * ‖windowTransform f q‖ ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
