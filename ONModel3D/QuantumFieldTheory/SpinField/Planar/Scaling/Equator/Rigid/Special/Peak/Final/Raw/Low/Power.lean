module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Combine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Account for the center volume in units of the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open scoped ContDiff
open Leibniz (Bounded)

variable {D A A' H τ L E C K G F : ℝ}

theorem thin (hr : 0 < R) (hl : 1 ≤ ℓ) (he : R ≤ ℓ) :
    (1+(1/4)/side R)^(1/8:ℝ) ≤ 10^6*ℓ/R^(1/8:ℝ) := by
  have hp := zero_lt_one.trans_le hl
  have hh : 1+(1/4)/side R ≤ 10^6*ℓ/R := by
    unfold side
    field_simp
    linarith only [hl,he]
  refine (rpow_le_rpow (by unfold side; positivity) hh (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_
  rw [div_rpow (by positivity) hr.le]
  exact div_le_div_of_nonneg_right (rpow_le_self_of_one_le
    (by linarith only [hl]) (by norm_num)) (by positivity)

theorem volume_cost (hr : 0 < R) (hl : 1 ≤ ℓ) (he : R ≤ ℓ) :
    R^3*(R*cost R) ≤ 10^24*ℓ^4*R^(7/8:ℝ) := by
  have hp := zero_lt_one.trans_le hl
  have hv : R^3/side R^3 ≤ (2*10^5*ℓ)^3 := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by unfold side; positivity) ?_ 3
    rw [side,div_div_eq_mul_div]
    field_simp
    linarith only [hl,he]
  have hw : R/R^(1/8:ℝ) = R^(7/8:ℝ) := by
    rw [show (7/8:ℝ) = 1-1/8 by norm_num,rpow_sub hr,rpow_one]
  have hh := mul_le_mul hv (mul_le_mul_of_nonneg_left (thin hr hl he) hr.le)
    (by unfold side; positivity) (by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans ?_)
  · unfold cost
    ring
  rw [show (2*10^5*ℓ)^3*(R*(10^6*ℓ/R^(1/8:ℝ))) =
    (8*10^21*ℓ^4)*(R/R^(1/8:ℝ)) by ring,hw]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)) (by positivity)

theorem scaled {J V : ℝ}
    (hr : 0 < R) (hl : 1 ≤ ℓ) (he : R ≤ ℓ)
    (hc : 0 ≤ C) (hj : 0 ≤ J) (hv : 0 ≤ V) :
    C*R^3*(J*R*V*cost R) ≤ C*J*10^24*ℓ^4*R^(7/8:ℝ)*V := by
  have hh := mul_le_mul_of_nonneg_left (volume_cost hr hl he)
    (by positivity : 0 ≤ C*J*V)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_) <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
