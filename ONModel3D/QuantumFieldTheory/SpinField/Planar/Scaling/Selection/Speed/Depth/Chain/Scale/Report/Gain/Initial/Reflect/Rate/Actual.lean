module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Rate.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one price for all physical alarm intersections on a side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Rates

variable {b g a J c κ H K C d f o U : ℝ} {n : ℕ} {z : Site}

theorem logarithm (h : Rates b g a J c κ H K C d n) {u v : ℝ}
    (ho : o ≤ d^v) (hu : u ≤ -(1/40)+v) : d^(-(1/40:ℝ))*o ≤ d^u := by
  have hd := h.pos
  exact (mul_le_mul_of_nonneg_left ho (Real.rpow_nonneg hd.le _)).trans
    ((Real.rpow_add hd _ _).symm.trans_le (h.weaker hu))

theorem actual_ring (h : Rates b g a J c κ H K C d n) (hf : 0 ≤ f) (ho : o ≤ d^(1/5:ℝ)) :
    d^(-(1/40:ℝ))*f*o + H*(K*d^(20*g)*(H^2*U^2)) ≤
      C*d^(1/10:ℝ)*f + C*d^(20*g)*U^2 := by
  have hd := h.pos
  have h₁ := h.logarithm ho (show (1/10:ℝ) ≤ -(1/40)+1/5 by norm_num)
  refine add_le_add ?_ ?_
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (h₁.trans (le_mul_of_one_le_left (by positivity) h.one)) hf
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.cubic
      (Real.rpow_nonneg hd.le _)) (sq_nonneg U))
    exact le_of_eq (by ring)

theorem actual_alarm (h : Rates b g a J c κ H K C d n) (hf : 0 ≤ f) (ho : o ≤ d^(1/3:ℝ)) :
    d^(-(1/40:ℝ))*o*((κ⁻¹)^27*f) + H^2*(K*(d^(20*g)*Wall.decay b z)*U^2) ≤
      C*d^(1/5:ℝ)*f + C*d^(20*g)*Wall.decay b z*U^2 := by
  have hd := h.pos
  have hk := h.floor
  have h₁ := h.logarithm ho (show (1/5:ℝ) ≤ -(1/40)+1/3 by norm_num)
  have hk' : (κ⁻¹)^27 ≤ C := (le_mul_of_one_le_left (by positivity) one_le_two).trans h.rows
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'
      (Real.rpow_nonneg hd.le _)) hf)
    rw [mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hf
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.square (Real.rpow_nonneg hd.le _)) (Wall.decay_nonneg _ _))
      (sq_nonneg U))
    exact le_of_eq (by ring)

theorem actual_fault (h : Rates b g a J c κ H K C d n) :
    H^3*(U^2*d^(1/6:ℝ)) ≤ C*d^(1/6:ℝ)*U^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.cube
    (Real.rpow_nonneg h.pos.le _)) (sq_nonneg U))
  exact le_of_eq (by ring)

end Rates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
