module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Add one common time displacement to both log-radius labels.
A bounded density of this displacement gives a bounded marginal
density for each label, without regularity of the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The marginal is dominated by a constant multiple of length measure. -/
def Density (μ : Measure Ω) (x : Ω → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ μ.map x ≤ C • (volume : Measure ℝ)

def shift (x : Ω → ℝ) (w : Ω × ℝ) := w.2 + x w.1

variable {μ : Measure Ω} {τ : Measure ℝ} {x y : Ω → ℝ} {R L : ℝ}

theorem shift_measurable (hx : Measurable x) : Measurable (shift x) :=
  measurable_snd.add (hx.comp measurable_fst)

theorem shift_support (h : ∀ᵐ r ∂μ, |x r| ≤ R ∧ |y r| ≤ R)
    (ht : ∀ᵐ t ∂τ, |t| ≤ L) :
    ∀ᵐ w ∂μ.prod τ, |shift x w| ≤ L + R ∧ |shift y w| ≤ L + R := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae ht] with w hw hs
  exact ⟨(abs_add_le _ _).trans (add_le_add hs hw.1),
    (abs_add_le _ _).trans (add_le_add hs hw.2)⟩

theorem density_shift [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
    {C : ℝ≥0∞} (hc : C ≠ ∞) (ht : τ ≤ C • (volume : Measure ℝ)) (hx : Measurable x) :
    Density (μ.prod τ) (shift x) := by
  refine ⟨C, hc, Measure.le_iff.mpr fun A hA => ?_⟩
  rw [Measure.map_apply (shift_measurable hx) hA,
    Measure.prod_apply ((shift_measurable hx) hA)]
  refine (lintegral_mono (g := fun _ : Ω => (C • (volume : Measure ℝ)) A) ?_).trans ?_
  · intro r
    change τ ((· + x r) ⁻¹' A) ≤ _
    refine (Measure.le_iff'.mp ht _).trans ?_
    have hm : Measurable (fun u : ℝ => u + x r) := measurable_id.add_const _
    rw [smul_apply, smul_apply, ← Measure.map_apply hm hA, map_add_right_eq_self]
  · simp

/-- Local integrability of an arm in the physical time variable
suffices to integrate it against the translated label. -/
theorem Density.integrable (h : Density μ x) (hx : Measurable x)
    (hs : ∀ᵐ r ∂μ, |x r| ≤ R) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Icc (-R) R)) : Integrable (fun r => f (x r)) μ := by
  obtain ⟨C, hc, ht⟩ := h
  have he := (integrable_indicator_iff measurableSet_Icc).mpr hi
  refine ((he.of_measure_le_smul hc ht).comp_measurable hx).congr ?_
  filter_upwards [hs] with r hr
  exact indicator_of_mem (show x r ∈ Icc (-R) R from abs_le.mp hr) f

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
