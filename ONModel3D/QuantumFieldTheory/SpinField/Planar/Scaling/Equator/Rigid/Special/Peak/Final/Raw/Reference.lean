module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unit and source center at a fixed patch suffice for the
whole family of gate derivatives inside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped BoundedContinuousFunction ContDiff

variable {F : Frame} {w : Window} {P : Tile} {L : ℝ} {q : Point 2}
    {W : Point 2 → ℝ} {ε : ℝ}

open Source.Gate (width width_pos origin)
open Final.Moment (depth)

namespace Patch

variable (e : Patch P B)
include e

theorem radius_lower (hx : ‖x‖ ≤ 1) : ‖P.center‖ ≤ 2 * ‖P.source x‖ := by
  have he := norm_le_norm_add_norm_sub (P.source x) P.center
  rw [show P.source x - P.center = P.side • x by simp [Tile.source],
    norm_smul,Real.norm_of_nonneg e.positive.le] at he
  linarith only [he,mul_le_of_le_one_right e.positive.le hx,e.small,e.positive]

theorem angle (hx : ‖x‖ ≤ 1) : P.side ≤ ‖P.source x‖/100 := by
  linarith only [e.radius_lower hx,e.small,e.positive]

theorem scale_pos (x : Point 2) : 0 < Source.Gate.scale P.t P.s P.u x :=
  mul_pos (mul_pos (exp_pos _) (width_pos e.curve)) (U_pos e.curve.le _ _)

theorem u_bound (hs : B = Source.Gate.scale P.t P.s P.u P.center) :
    √P.s * P.u * P.side ≤ 1 := by
  have hp := U_pos e.curve.le P.center P.u
  have hj := J_pos e.curve.le P.center e.time.1
  have hu := e.time.1
  have hr := sqrt_pos.mpr e.curve
  have hw := width_pos e.curve
  have he : P.u*U P.s P.center P.u ≤ J P.s P.center P.u := by
    have hq := e.radial_pos
    have hd := D_pos e.curve.le P.center
    unfold Source.Motion.U Source.Motion.J
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_of_le_one_left hd.le e.time.2]
  have hc : P.side * P.speed ≤ B := by
    linarith only [e.size,mul_pos e.positive e.fast]
  rw [hs,e.rate,Source.Gate.scale] at hc
  have h₁ : P.side * J P.s P.center P.u ≤ Source.Gate.width P.s * U P.s P.center P.u := by
    apply le_of_mul_le_mul_left _ (exp_pos P.t)
    linarith only [hc]
  have h₂ : P.u*P.side ≤ Source.Gate.width P.s := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_left he e.positive.le,h₁]
  rw [mul_assoc,mul_comm,← le_div_iff₀ hr,one_div]
  exact h₂.trans (min_le_right ..)

theorem scale_le (hx : ‖x‖ ≤ 1) :
    Source.Gate.scale P.t P.s P.u P.center ≤ 2*Source.Gate.scale P.t P.s P.u (P.source x) := by
  have hp := mul_pos (exp_pos P.t) (width_pos e.curve)
  unfold Source.Gate.scale
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hq := e.radial_pos
  have hr := Q_nonneg e.curve.le (P.source x)
  have hu := sq_nonneg P.u
  have hd := D_pos e.curve.le P.center
  have ht := D_pos e.curve.le (P.source x)
  have h₁ : D P.s P.center ≤ 4/3*D P.s (P.source x) := by
    unfold D
    linarith only [(abs_le.mp (e.close hx)).1]
  have h₂ : 1+P.u^2*Q P.s (P.source x) ≤ (5/4)*(1+P.u^2*Q P.s P.center) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (e.close hx)).2 hu]
  unfold Source.Motion.U
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₃ : 0 < 1+P.u^2*Q P.s P.center := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₂ hd.le,
    mul_le_mul_of_nonneg_right h₁ h₃.le,mul_pos ht h₃]

theorem threshold (hs : B = Source.Gate.scale P.t P.s P.u P.center) (hx : ‖x‖ ≤ 1) :
    B * depth (origin P.s P.u P.center) ≤
    8 * (Source.Gate.scale P.t P.s P.u (P.source x) * depth (origin P.s P.u (P.source x))) := by
  have h : depth (origin P.s P.u P.center) ≤ 4 * depth (origin P.s P.u (P.source x)) := by
    simp only [depth,origin,norm_smul]
    linarith only [mul_le_mul_of_nonneg_left (e.radius_lower hx)
      (norm_nonneg (-(P.u / Source.Gate.width P.s))),mul_nonneg (norm_nonneg (-(P.u / Source.Gate.width P.s)))
        (norm_nonneg (P.source x))]
  rw [hs]
  refine (mul_le_mul (e.scale_le hx) h (by unfold depth; positivity)
    (mul_nonneg zero_le_two (e.scale_pos _).le)).trans_eq ?_
  ring

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
