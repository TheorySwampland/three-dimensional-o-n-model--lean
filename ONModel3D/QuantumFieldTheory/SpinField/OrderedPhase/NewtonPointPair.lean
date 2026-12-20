module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini's theorem for the signed three-dimensional Newton pairing.
The first slot is integrated at a fixed pole before testing the result
against the second slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

theorem integrable_newton_pair (f g : RealTest) :
    Integrable (fun p : Point 2 × Point 2 =>
      f p.1 * g p.2 / (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i)^2))) := by
  refine ((integrable_newton_product f g).div_const (4 * Real.pi)).mono' ?_ ?_
  · have h : Continuous (fun p : Point 2 × Point 2 => f p.1 * g p.2) :=
      (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
    exact (h.measurable.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards with p
    have hc : 0 ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
    rw [norm_div,Real.norm_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)),
      Real.norm_eq_abs,div_mul_eq_div_div_swap]

theorem integral_newton_pair (f g : RealTest) :
    (∫ p : Point 2 × Point 2, f p.1 * g p.2 / (4 * Real.pi * Real.sqrt
      (∑ i, (p.1 i - p.2 i)^2))) =
      ∫ y, (∫ x : Point 2, f x / (4 * Real.pi * Real.sqrt (∑ i, (x i - y i)^2))) * g y := by
  refine (integral_prod_symm _ (μ := volume) (ν := volume) (integrable_newton_pair f g)).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_div_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
