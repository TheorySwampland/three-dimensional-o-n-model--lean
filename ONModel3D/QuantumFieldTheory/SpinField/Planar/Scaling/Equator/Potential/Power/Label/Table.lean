module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Primitive
import Mathlib.MeasureTheory.Integral.Prod

/-! Take both physical labels from a common probability space.
No product structure or density is required for their distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean at a single aperture before taking the power average. -/
def raw (M : ℝ → ℝ → ℝ → ℝ) (μ : Measure Ω) (x y : Ω → ℝ) (t b : ℝ) :=
  ∫ r, M b (t + x r) (t + y r) ∂μ

/-- The angular table, parametrized by time and log aperture. -/
def table (M : ℝ → ℝ → ℝ → ℝ) (p : ℝ) (μ : Measure Ω) (x y : Ω → ℝ) (w : ℝ × ℝ) :=
  raw (mixture M (law p)) μ x y w.1 (Real.exp w.2)

/-- Pointwise angular control has already been established on bounded
sets of physical log radii. The label support is fixed independently
of time and aperture. -/
structure Label (M : ℝ → ℝ → ℝ → ℝ) (B : ℝ) (μ : Measure Ω) (x y : Ω → ℝ) (R : ℝ) : Prop where
  left : Measurable x
  right : Measurable y
  support : ∀ᵐ r ∂μ, |x r| ≤ R ∧ |y r| ≤ R
  meas : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2)
  bound : Envelope M B

variable {M : ℝ → ℝ → ℝ → ℝ} {B R b p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ}

namespace Label

theorem measurable (h : Label M B μ x y R) (t : ℝ) : Measurable (raw M μ x y t) := by
  have hh : Measurable (fun w : ℝ × Ω => M w.1 (t + x w.2) (t + y w.2)) :=
    h.meas.comp (show Measurable (fun w : ℝ × Ω => ((t + x w.2, t + y w.2), w.1)) from
      ((measurable_const.add (h.left.comp measurable_snd)).prodMk
        (measurable_const.add (h.right.comp measurable_snd))).prodMk measurable_fst)
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem shifted (h : Label M B μ x y R) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ r ∂μ, ∀ b ∈ Ioc 0 B,
      |M b (t + x r) (t + y r)| ≤ C * (1 + |Real.log b|) := by
  obtain ⟨r, hr⟩ := h.support.exists
  obtain ⟨C, hc, he⟩ := h.bound (|t| + R) (add_nonneg (abs_nonneg _)
    ((abs_nonneg _).trans hr.1))
  refine ⟨C, hc, ?_⟩
  filter_upwards [h.support] with r hr b hb
  exact he _ hb _ _ ((abs_add_le _ _).trans (add_le_add le_rfl hr.1))
    ((abs_add_le _ _).trans (add_le_add le_rfl hr.2))

omit [IsProbabilityMeasure μ] in
theorem section_measurable (h : Label M B μ x y R) (t b : ℝ) :
    Measurable (fun r => M b (t + x r) (t + y r)) :=
  h.meas.comp (show Measurable (fun r => ((t + x r, t + y r), b)) from
    ((measurable_const.add h.left).prodMk (measurable_const.add h.right)).prodMk measurable_const)

theorem section_integrable (h : Label M B μ x y R) (t : ℝ) (hb : b ∈ Ioc 0 B) :
    Integrable (fun r => M b (t + x r) (t + y r)) μ := by
  obtain ⟨C, _, he⟩ := h.shifted t
  refine (integrable_const (C * (1 + |Real.log b|))).mono'
    (h.section_measurable t b).aestronglyMeasurable ?_
  filter_upwards [he] with r hr
  rw [Real.norm_eq_abs]
  exact hr b hb

end Label

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
