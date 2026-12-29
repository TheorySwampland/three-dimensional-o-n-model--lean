module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Matching
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Uniform means on successive angular intervals and their common parametrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Set MeasureTheory

def dyadic (f : ℝ → ℝ) (w : ℝ) := (∫ b in w..2*w, f b)/w

theorem dyadic_double (f : ℝ → ℝ) (w : ℝ) :
    dyadic f (2*w) = dyadic (fun b => f (2*b)) w := by
  rw [dyadic,dyadic,intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0),
    smul_eq_mul]
  ring

theorem dyadic_const (c : ℝ) {w : ℝ} (hw : 0 < w) : dyadic (fun _ => c) w = c := by
  rw [dyadic,intervalIntegral.integral_const,smul_eq_mul,div_eq_iff hw.ne']
  ring

theorem dyadic_diff {f g : ℝ → ℝ} {w C : ℝ} (hw : 0 < w)
    (hf : IntervalIntegrable f volume w (2*w)) (hg : IntervalIntegrable g volume w (2*w))
    (h : ∀ b ∈ Icc w (2*w), |f b - g b| ≤ C) :
    |dyadic f w - dyadic g w| ≤ C := by
  rw [dyadic,dyadic,← sub_div,← intervalIntegral.integral_sub hf hg,abs_div,abs_of_pos hw,
    div_le_iff₀ hw,← Real.norm_eq_abs]
  have hw' : w ≤ 2*w := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq ?_
  · intro b hb
    rw [uIoc_of_le hw'] at hb
    exact (Real.norm_eq_abs _).trans_le (h b (Ioc_subset_Icc_self hb))
  rw [abs_of_nonneg (sub_nonneg.mpr hw')]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
