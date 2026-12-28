module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Response
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exhausting the bounded regions in the one-sided temperature integral.
The heat mark is assumed integrable only on the retained regions. The
bound uniform in the region proves integrability on the whole space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X]

/-- The excluded neighborhoods of the outer magnetic insertions can
shrink with `k`. Their centers need never belong to a retained region. -/
structure Region (μ : Measure X) (Ω : ℕ → Set X) (ρ : ℝ → X → ℝ) (C : ℝ → ℝ) : Prop where
  cover : AECover μ atTop Ω
  nonneg : ∀ᵐ z ∂μ, 0 ≤ ρ 0 z
  finite : ∀ k, IntegrableOn (ρ 0) (Ω k) μ
  continuous : ∀ k, Continuous (fun u => ∫ z in Ω k, ρ u z ∂μ)
  loss : ∀ k, ∀ᶠ h : ℝ in 𝓝[>] 0,
    3 * (∫ u in (0 : ℝ)..h, ∫ z in Ω k, ρ u z ∂μ) ≤ C 0 - C h

namespace Region

variable {μ : Measure X} {Ω : ℕ → Set X} {ρ : ℝ → X → ℝ} {C f : ℝ → ℝ} {t y a : ℝ}

theorem integrable (h : Region μ Ω ρ C) (hs : UniformDose C f t y a)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 1) 0) : Integrable (ρ 0) μ := by
  refine h.cover.integrable_of_integral_bounded_of_nonneg_ae
    (-(a + reading f) / (3*t*y)) h.finite h.nonneg ?_
  refine Eventually.of_forall fun k => ?_
  have hₖ : Truncation C (fun _ u => ∫ z in Ω k, ρ u z ∂μ) (∫ z in Ω k, ρ 0 z ∂μ) :=
    ⟨fun _ => h.continuous k, fun _ => integral_nonneg_of_ae (ae_restrict_of_ae h.nonneg),
      tendsto_const_nhds, fun _ => h.loss k⟩
  exact (hₖ.total hs hf).2

/-- Recover the full heat integral only after the derivative estimate
has been proved on every retained region. -/
theorem exhaust (h : Region μ Ω ρ C) (hs : UniformDose C f t y a)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 1) 0) :
    Truncation C (fun k u => ∫ z in Ω k, ρ u z ∂μ) (∫ z, ρ 0 z ∂μ) :=
  ⟨h.continuous, fun _ => integral_nonneg_of_ae (ae_restrict_of_ae h.nonneg),
    h.cover.integral_tendsto_of_countably_generated (h.integrable hs hf), h.loss⟩

theorem total (h : Region μ Ω ρ C) (hs : UniformDose C f t y a)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 1) 0) :
    0 ≤ (∫ z, ρ 0 z ∂μ) ∧ (∫ z, ρ 0 z ∂μ) ≤ -(a + reading f) / (3*t*y) :=
  (h.exhaust hs hf).total hs hf

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
