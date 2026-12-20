module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Saturation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Gibbs

/-! The three linear constraints retained under translation averaging
in the last section of continuity/resample.md. The surface inequality
already suffices for the full Gibbs law once stationarity is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

open Activation (Record pr)

variable {N : ℕ+}

structure AlignedConstraints (i j : Fin N) (β : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (b : Site → ℝ)
    (κ : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  projection : ∀ H : C(Record i j,ℝ),
    (∫ τ, H (pr i j τ) ∂κ.toMeasure) = ∫ τ, H (pr i j τ) ∂μ.toMeasure
  lower : ∀ x : Site, b x ≤ ∫ τ, (square i τ x).val ∂κ.toMeasure
  surface : ∀ (r : ℕ) (F : SpinConfiguration N → ℝ), Continuous F → (∀ σ, 0 ≤ F σ) →
    DependsOn F (box (r+1) : Set Site) →
    (∫ σ, F σ ∂κ.toMeasure) ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
      ∫ σ, F σ ∂μ.toMeasure

namespace AlignedConstraints

variable {i j : Fin N} {β : ℝ} {μ κ : ProbabilityMeasure (SpinConfiguration N)}
    {b : Site → ℝ}

theorem surfaceBound (h : AlignedConstraints i j β μ b κ) : Replacement.SurfaceBound κ μ :=
  ⟨248 * |β|,h.surface⟩

theorem gibbs (h : AlignedConstraints i j β μ b κ) (ht : IsTranslationInvariant κ)
    (hμ : IsGibbsState β μ) : IsGibbsState β κ := h.surfaceBound.gibbs ht hμ

end AlignedConstraints

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
