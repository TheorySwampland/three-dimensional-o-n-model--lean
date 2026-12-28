module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Basic

/-! Means of bounded readings on finite magnetic records of a field, including null records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record

open Critical MeasureTheory

def mean (μ : FieldLaw 2) (b : ℕ → Cut) (j : ℕ) (Y : Field 2 → ℝ)
    (r : Cell.Row j) : ℝ :=
  (∫ ω in {ω | Cell.read b j ω = r}, Y ω ∂μ.toMeasure) /
    μ.toMeasure.real {ω | Cell.read b j ω = r}

variable (μ : FieldLaw 2) (b : ℕ → Cut) (j : ℕ) {Y : Field 2 → ℝ}

theorem mean_mass (Y : Field 2 → ℝ) (r : Cell.Row j) :
    μ.toMeasure.real {ω | Cell.read b j ω = r} * mean μ b j Y r =
      ∫ ω in {ω | Cell.read b j ω = r}, Y ω ∂μ.toMeasure := by
  by_cases h : μ.toMeasure {ω | Cell.read b j ω = r} = 0
  · rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure, Measure.real, h,
      ENNReal.toReal_zero, zero_mul]
  exact mul_div_cancel₀ _ (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'

theorem mean_mem (hY : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) (r : Cell.Row j) :
    mean μ b j Y r ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (∫ ω in {ω | Cell.read b j ω = r}, Y ω ∂μ.toMeasure) ≤
      ∫ _ in {ω | Cell.read b j ω = r}, (1 : ℝ) ∂μ.toMeasure :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (hY ω).1)
      (integrable_const _) (Filter.Eventually.of_forall fun ω => (hY ω).2)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  unfold mean
  exact ⟨div_nonneg (integral_nonneg fun ω => (hY ω).1) measureReal_nonneg,
    div_le_one_of_le₀ h measureReal_nonneg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record
end
