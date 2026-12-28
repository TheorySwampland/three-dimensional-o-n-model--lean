module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Partition

/-! Quantization cannot increase the mean L¹ distance of the
Gaussian densities. The bound does not depend on the cell count. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Partition

open MeasureTheory StatisticalMechanics.FixedCenter.Five

variable {W E I : Type} [Fintype I] [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] [MeasurableSpace E] {π : Measure E}
    [IsProbabilityMeasure π] (P : Partition W (I × Fin 2) π)
    {F G : E → I × Fin 2 → ℝ} {d : ℝ}

theorem variation (hF : Measurable F) (hG : Measurable G)
    (h : ∀ e, ‖G e - F e‖ ≤ d) :
    (∑ w, |P.mass F w - P.mass G w|) ≤ Shift.constant I * d := by
  let f := fun p => |weight F p - weight G p|
  have hx := integrable_weight π hF
  have hz := integrable_weight π hG
  have hi : Integrable f (π.prod volume) := (hx.sub hz).abs
  have ha : (∑ w, |P.mass F w - P.mass G w|) ≤ ∫ p, f p ∂π.prod volume := by
    rw [← P.decoder.sum_bin hi]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mass,mass,← integral_sub hx.integrableOn hz.integrableOn]
    exact abs_integral_le_integral_abs
  rw [integral_prod _ hi] at ha
  refine ha.trans ((integral_mono hi.integral_prod_left
    (integrable_const (Shift.constant I * d)) ?_).trans_eq ?_)
  · exact fun e => (Shift.bound (F e) (G e)).trans
      (mul_le_mul_of_nonneg_left (h e) (Shift.constant_pos I).le)
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Partition
