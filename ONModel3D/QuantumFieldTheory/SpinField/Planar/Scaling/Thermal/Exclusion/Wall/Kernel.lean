module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Trial
public import Mathlib.Probability.Kernel.Basic

/-! Auxiliary bond experiments over a spin configuration. The kernel keeps
the sampled spins, so a spin density passes through the experiment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {spin : Ω → SpinConfiguration 2}
    {μ : Measure (SpinConfiguration 2)} {P : Measure Ω} {κ : Kernel (SpinConfiguration 2) Ω}

theorem kernel_weight (hs : Measurable spin) (hp : P = μ.bind κ)
    (hr : ∀ σ, ∀ᵐ ω ∂κ σ, spin ω = σ)
    {w : SpinConfiguration 2 → ℝ≥0∞} (hw : Measurable w) {E : Set Ω} (hE : MeasurableSet E) :
    (P.withDensity (w ∘ spin)) E = ∫⁻ σ, w σ * κ σ E ∂μ := by
  rw [hp, withDensity_apply _ hE, ← lintegral_indicator hE,
    Measure.lintegral_bind κ.aemeasurable ((hw.comp hs).indicator hE).aemeasurable]
  refine lintegral_congr fun σ => ?_
  rw [lintegral_indicator hE, ← setLIntegral_const]
  exact lintegral_congr_ae ((ae_restrict_of_ae (hr σ)).mono fun _ h => congrArg w h)

theorem map_spin (hs : Measurable spin) (hp : P = μ.bind κ)
    [IsMarkovKernel κ] (hr : ∀ σ, ∀ᵐ ω ∂κ σ, spin ω = σ) : P.map spin = μ := by
  ext E hE
  rw [hp, Measure.map_apply hs hE, Measure.bind_apply (hs hE) κ.aemeasurable,
    ← lintegral_indicator_one hE]
  refine lintegral_congr fun σ => ?_
  have he : (spin ⁻¹' E) =ᵐ[κ σ] ((fun _ : Ω => σ) ⁻¹' E) :=
    (hr σ).mono fun ω h => by simp [Set.mem_preimage, h]
  rw [measure_congr he]
  by_cases h : σ ∈ E <;> simp [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
