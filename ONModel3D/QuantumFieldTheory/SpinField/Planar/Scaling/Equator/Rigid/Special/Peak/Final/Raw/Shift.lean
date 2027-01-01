module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Track the shift of the physical center under the *variable*
normalization. The radial coefficient changes in inverse proportion
to the original angular radius, even very far from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Source.Motion
open Source.Gate (Data mark parameters ratio coeff polynomial denom depth depth_pos
  safe safe_eq safe_pos fixed factor factor_pos)
open scoped ContDiff Topology

variable {t s u A B : ℝ} {x y z v p : Point 2}

def dilation (P : Tile) (x : Point 2) :=
  U P.s P.center P.u / U P.s (P.source x) P.u

variable {P : Tile} (e : Patch P B)
include e

theorem relative_formula (x : Point 2) :
    dilation P x - 1 =
      (1-P.u^2)*(Q P.s P.center - Q P.s (P.source x)) /
        (D P.s (P.source x)*(1+P.u^2*Q P.s P.center)) := by
  have h₁ := Q_nonneg e.curve.le (P.source x)
  have h₂ := e.radial_pos
  unfold dilation Source.Motion.U Source.Motion.D
  field_simp
  ring

theorem relative_bound (hx : ‖x‖ ≤ 1) :
    |dilation P x - 1| * ‖P.center‖ ≤ 24*P.side := by
  have h₁ := D_pos e.curve.le (P.source x)
  have h₂ := e.radial_pos
  have h₃ : 1 ≤ 1+P.u^2*Q P.s P.center := le_add_of_nonneg_right (by positivity)
  have h₄ : 0 < 1+P.u^2*Q P.s P.center := one_pos.trans_le h₃
  have hh := e.relative hx (show ‖(0:Point 2)‖ ≤ 1 by norm_num)
  rw [show P.source 0 = P.center by simp [Tile.source],sub_zero] at hh
  have hh' := (abs_le.mp (e.close hx)).1
  have he : 0 ≤ 1-P.u^2 := sub_nonneg.mpr (pow_le_one₀ e.time.1 e.time.2)
  rw [relative_formula e,abs_div,abs_mul,abs_of_pos (mul_pos h₁ h₄),abs_of_nonneg he,
    abs_sub_comm (Q P.s P.center),div_mul_eq_mul_div,div_le_iff₀ (mul_pos h₁ h₄)]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
    (sub_le_self _ (sq_nonneg P.u))) e.centre.le).trans (hh.trans ?_)
  have hd := le_mul_of_one_le_right h₁.le h₃
  have hm : 16*Q P.s P.center ≤ 24*(D P.s (P.source x)*(1+P.u^2*Q P.s P.center)) := by
    unfold Source.Motion.D at hd ⊢
    linarith only [hd,hh',h₂]
  linarith only [mul_le_mul_of_nonneg_right hm e.positive.le,
    mul_le_of_le_one_right (mul_pos h₂ e.positive).le hx]

theorem relative_small (hx : ‖x‖ ≤ 1) : |dilation P x - 1| ≤ 1/40 := by
  apply le_of_mul_le_mul_right _ e.centre
  linarith only [relative_bound e hx,e.small,e.positive]

theorem narrow (hs : B = Source.Gate.scale P.t P.s P.u P.center) :
    √P.s*P.u*P.side ≤ 1/1000 := by
  have hp := U_pos e.curve.le P.center P.u
  have hu := e.time.1
  have hr := sqrt_pos.mpr e.curve
  have he : P.u*U P.s P.center P.u ≤ J P.s P.center P.u := by
    have hq := e.radial_pos
    have hd := D_pos e.curve.le P.center
    unfold Source.Motion.U Source.Motion.J
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_of_le_one_left hd.le e.time.2]
  have hc := e.size
  rw [hs,e.rate,Source.Gate.scale] at hc
  have h₁ : 1000*P.side * J P.s P.center P.u ≤
      Source.Gate.width P.s * U P.s P.center P.u := by
    apply le_of_mul_le_mul_left _ (exp_pos P.t)
    linarith only [hc]
  have h₂ : 1000*P.u*P.side ≤ Source.Gate.width P.s := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_left he e.positive.le,h₁]
  have h₃ : 1000*P.u*P.side ≤ (√P.s)⁻¹ := h₂.trans (min_le_right ..)
  rw [← one_div,le_div_iff₀ hr] at h₃
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile
end
