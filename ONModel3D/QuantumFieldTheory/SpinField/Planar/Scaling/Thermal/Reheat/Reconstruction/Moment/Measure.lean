module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reassemble the two positive moment measures as one signed radial
remainder supported above the prescribed energy. The endpoint
correction cancels before the Radon–Nikodym densities are used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open MeasureTheory Filter

variable {s : ℕ → ℝ} {D : ℝ}

theorem Regular.measure (h : Regular s D) (a : ℝ) :
    ∃ (μ : Measure ℝ) (f : ℝ → ℝ), Integrable f μ ∧ (∫ E, |f E| ∂μ) ≤ D ∧
      (∀ᵐ E ∂μ, a ≤ E) ∧ ∀ k, weight a k * s k = ∫ E, weight E k * f E ∂μ := by
  obtain ⟨P,N,hm,hs,ha⟩ := h.measures
  let μ := (P : Measure Segment).map (energy a)
  let ν := (N : Measure Segment).map (energy a)
  have hx : ∀ᵐ E ∂μ, a ≤ E := energy_support P a
  have hy : ∀ᵐ E ∂ν, a ≤ E := energy_support N a
  obtain ⟨f,hf,hd,he⟩ := density μ ν
  refine ⟨μ+ν,f,hf,hd.trans ?_,ae_add_measure_iff.mpr ⟨hx,hy⟩,?_⟩
  · unfold μ ν
    rw [energy_mass,energy_mass]
    exact hm
  intro k
  rw [he _ (weight_integrable μ hx k) (weight_integrable ν hy k)]
  unfold μ ν
  rw [energy_integral,energy_integral,← hs k,ha]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
