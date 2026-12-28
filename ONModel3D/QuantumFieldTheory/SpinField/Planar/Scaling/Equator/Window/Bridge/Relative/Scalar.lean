module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Entropy
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local prediction contributes its square cutoff times relative entropy,
together with a remainder paid by matched high moments under both laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory Set
open Ramp.Budget.Trial.Substitute

variable {a b T : ℝ} {n : ℕ}

theorem triangular (ha : 0 < a) (hb : 0 < b) :
    (a-b)^2 / (a+b) ≤ 2 * delta a b := by
  have hc : ContinuousOn (fun t => (1-t) * curvature a b t) (Icc 0 1) := by
    unfold curvature
    refine (continuous_const.sub continuous_id).continuousOn.mul
      (continuousOn_const.div ?_ fun t ht => (blend_pos ha hb ht).ne')
    unfold blend
    fun_prop
  have hm : (∫ t in (0:ℝ)..1, (1-t) * ((a-b)^2 / (a+b))) ≤
      ∫ t in (0:ℝ)..1, (1-t) * curvature a b t := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hc.integrableOn_Icc)
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
    apply div_le_div_of_nonneg_left (sq_nonneg _) (blend_pos ha hb ht)
    unfold blend
    linarith only [mul_nonneg ha.le (sub_nonneg.mpr ht.2), mul_nonneg hb.le ht.1]
  rw [triangle,delta_eq ha hb] at hm
  linarith only [hm]

theorem local_bound (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) (n : ℕ) (m : ℝ) :
    m^2 * ((a-b)^2 / (a+b)) ≤
      2*T * delta a b + 1/T^n * (m^(2*(n+1)) * (a+b)) := by
  have hd := delta_nonneg ha hb
  rcases le_total (m^2) T with hm|hm
  · refine le_trans ?_ (le_add_of_nonneg_right (by rw [pow_mul]; positivity))
    exact (mul_le_mul hm (triangular ha hb) (by positivity) ht.le).trans_eq (by ring)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have he : (a-b)^2 / (a+b) ≤ a+b := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_pos ha hb]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),pow_mul,pow_succ]
  exact (show m^2 * (a+b) * T^n ≤ m^2 * (a+b) * (m^2)^n from
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hm _) (by positivity)).trans_eq (by ring)

theorem discrepancy (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) (n : ℕ) (m d : ℝ) :
    4*d * (a*m - b*m) ≤
      d^2 * (a+b) + 8*T * delta a b + 4/T^n * (m^(2*(n+1))*a + m^(2*(n+1))*b) := by
  have hh : 4*d*(a*m-b*m) - d^2*(a+b) ≤ 4 * (m^2 * ((a-b)^2/(a+b))) := by
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (d*(a+b)-2*m*(a-b))]
  have h := local_bound ha hb ht n m
  simp only [div_eq_mul_inv] at h hh ⊢
  linarith only [h,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
