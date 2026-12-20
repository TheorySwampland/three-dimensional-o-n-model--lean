module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! A change of variables and the quadratic cost of a phase gradient,
ising-ii/annulus/twist.md, lines 118–125, and os/vector/bridge.md,
lines 54–59. Pairing opposite phases cancels their odd parts. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram.XY

variable {I E : Type} [Fintype I] [Fintype E]

theorem partition_shift (q : E → Charge I) (A : E → ℝ) (v : E → Circle) (a : I → Circle) :
    partition q A (fun e => q e a * v e) = partition q A v := by
  refine Eq.trans ?_ (integral_mul_left_eq_self (angleWeight q A v) a (μ := product I))
  apply integral_congr_ae
  filter_upwards with x
  simp only [angleWeight, map_mul, mul_assoc, mul_left_comm (q _ a)]

theorem partition_inv (q : E → Charge I) (A : E → ℝ) (v : E → Circle) :
    partition q A v⁻¹ = partition q A v := by
  refine Eq.trans ?_ (integral_inv_eq_self (angleWeight q A v) (product I))
  apply integral_congr_ae
  filter_upwards with x
  have he (e : E) : re (q e x * v⁻¹ e) = re (q e x⁻¹ * v e) := by
    rw [map_inv, Pi.inv_apply, show (q e x)⁻¹ * v e = (q e x * (v e)⁻¹)⁻¹ by
      rw [mul_inv, inv_inv]]
    simp only [re, Circle.coe_inv_eq_conj, Complex.conj_re]
  simp only [angleWeight, he]

private theorem phase_le (z : Circle) (t : ℝ) :
    re z ≤ t^2 / 2 + ((1/2 : ℝ) * re (z * Circle.exp t) +
      (1/2 : ℝ) * re (z * (Circle.exp t)⁻¹)) := by
  have hz : re z ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z))
  have he : re (Circle.exp t) = Real.cos t := Complex.exp_ofReal_mul_I_re _
  rw [← div_eq_mul_inv, real_div, real_mul, he]
  linarith only [mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (Real.cos_le_one t)),
    Real.one_sub_sq_div_two_le_cos (x := t)]

private theorem exp_midpoint_le (a b : ℝ) :
    Real.exp ((1/2 : ℝ) * a + (1/2 : ℝ) * b) ≤
      (1/2 : ℝ) * Real.exp a + (1/2 : ℝ) * Real.exp b :=
  convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

theorem partition_gradient (q : E → Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (t : E → ℝ) :
    partition q A 1 ≤ Real.exp ((∑ e, A e * (t e)^2) / 2) *
      partition q A (fun e => Circle.exp (t e)) := by
  let v (e : E) := Circle.exp (t e)
  let C := (∑ e, A e * (t e)^2) / 2
  have hb (x : I → Circle) :
      angleWeight q A 1 x ≤ Real.exp C *
        ((1/2 : ℝ) * angleWeight q A v x + (1/2 : ℝ) * angleWeight q A v⁻¹ x) := by
    unfold angleWeight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_midpoint_le _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    simp only [Pi.one_apply, mul_one, C, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib, Pi.inv_apply, v]
    refine Finset.sum_le_sum fun e _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (phase_le (q e x) (t e)) (hA e)]
  have hi (u : E → Circle) : Integrable (angleWeight q A u) (product I) :=
    (continuous_angleWeight _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ x, Real.exp C * ((1/2 : ℝ) * angleWeight q A v x +
          (1/2 : ℝ) * angleWeight q A v⁻¹ x) ∂product I :=
      integral_mono (hi _) ((((hi v).const_mul _).fun_add ((hi v⁻¹).const_mul _)).const_mul _) hb
    _ = _ := by
      rw [integral_const_mul, integral_add ((hi v).const_mul _) ((hi v⁻¹).const_mul _),
        integral_const_mul, integral_const_mul]
      change Real.exp C * (1/2 * partition q A v + 1/2 * partition q A v⁻¹) = _
      rw [partition_inv, ← add_mul, add_halves, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
