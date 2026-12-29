module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Support

/-! Pair a table with a field observable before the private
draw, and preserve the exact finite marginal under integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A]

theorem mean_pairing (W : Reader A) (n : ℕ) (f : (↥(box n) → A) → ℝ)
    {μ : FieldLaw 2} {F : Field 2 → ℝ} (hi : Integrable F μ.toMeasure) :
    (∫ ω, F ω * mean W n f ω ∂μ.toMeasure) =
      ∑ x, f x * (∫ ω, F ω * probability W (box n) x ω ∂μ.toMeasure) := by
  have h (x : ↥(box n) → A) :
      Integrable (fun ω => f x * (F ω * probability W (box n) x ω)) μ.toMeasure := by
    simp_rw [mul_comm (F _) (probability _ _ _ _)]
    exact (Image.weighted_integrable (Image.weight_measurable W _ x)
      (Image.weight_bounds W _ x) hi).const_mul _
  simp only [mean,Finset.mul_sum,mul_left_comm (F _) (f _)]
  rw [integral_finsetSum _ (fun x _ => h x)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

variable [MeasurableSpace A] [MeasurableSingletonClass A] {W : Reader A}
  {μ : FieldLaw 2} {q : Letters A}

theorem integral_mean (hdraw : W.sensor.draw μ = q) (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    (∫ ω, mean W n f ω ∂μ.toMeasure) = ∑ x, f x * entries q (box n) x := by
  have h := mean_pairing W n f (integrable_const (μ := μ.toMeasure) (1:ℝ))
  simp only [one_mul] at h
  rw [h,← hdraw]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (f x * ·) (Reference.Sensor.draw_entries W.sensor μ (box n) x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
