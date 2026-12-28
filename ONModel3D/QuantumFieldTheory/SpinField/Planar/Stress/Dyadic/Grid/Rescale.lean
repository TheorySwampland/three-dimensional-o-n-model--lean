module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Monotone

/-! # Restoring a common scale in sub-Gaussian estimates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
    {a B D : ℝ} {X : Ω → ℝ}

/-- Restore the deterministic scale without weakening the exponential moment. -/
theorem Controlled.of_div (h : Controlled ν a B (fun ω => X ω / D))
    (hD : 1 ≤ D) (hB : 0 ≤ B) :
    Controlled ν (a / D ^ 2) (B * D ^ 2) X := by
  have hd := zero_lt_one.trans_le hD
  have he (ω) : a / D ^ 2 * (X ω)^2 = a * (X ω / D)^2 := by field_simp
  have hv (ω) : (X ω / D) * D = X ω := div_mul_cancel₀ _ hd.ne'
  have hs (ω) : (X ω / D)^2 * D^2 = X ω ^ 2 := by rw [← mul_pow, hv]
  have hm := h.measurable.mul_const D
  have hi := h.integrable_sq.mul_const (D^2)
  have hb := mul_le_mul_of_nonneg_right h.sq (sq_nonneg D)
  rw [← integral_mul_const] at hb
  simp only [hv, hs] at hm hi hb
  refine ⟨hm, hi, hb, ?_, ?_⟩
  · simp only [he]
    exact h.integrable_exp
  · simp only [he]
    exact h.exp.trans (le_mul_of_one_le_right hB (one_le_pow₀ hD))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
