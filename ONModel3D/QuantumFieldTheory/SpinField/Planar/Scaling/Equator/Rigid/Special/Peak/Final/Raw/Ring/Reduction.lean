module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Mixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! State all three spatial estimates at the same annular scale.
The price of a source direction contains a small extra power of
the physical unit, absorbed uniformly in the reduction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

def thin (r : ℝ) := (1+r⁻¹)^(1/8:ℝ)

def weight (s u R : ℝ) (x : Point 2) :=
  radialCost s u R x * reserve (length s ‖x‖) *
    thin (length s ‖x‖*speed u (Q s x))

def total (s C K a : ℝ) :=
  K*a^2 * (C*Profile.span s^C) * (exp 1+1) * ((10^22:ℝ)^(1/8:ℝ)) * (width s)⁻¹

theorem total_pos (hs : 0 < s) {C K : ℝ} (hc : 1 ≤ C) (hk : 1 ≤ K) (a : ℝ) :
    0 ≤ total s C K a := by
  have hh := zero_lt_one.trans_le hc
  have hj := zero_lt_one.trans_le hk
  have hp := one_pos.trans_le (Profile.span_one hs)
  have hw := width_pos hs
  unfold total
  positivity

namespace Region

variable (e : Region s u R x)
include e

theorem loss_le (t h : ℝ) :
    (panel t s u R h x).loss (Source.Gate.scale t s u x) ≤
      (10^22:ℝ)^(1/8:ℝ)*thin (length s ‖x‖*speed u (Q s x)) := by
  have hh := e.positive_extent
  have hv := e.positive_speed
  have hr := e.active
  have hw := width_pos e.curve
  rw [e.loss_eq,thin,← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) e.price (by norm_num)

theorem weight_pos : 0 < weight s u R x := by
  have ha := e.angular_pos
  have hr := e.active
  have hv := e.positive_speed
  unfold weight reserve thin
  positivity

theorem reduction {C K : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hc : 1 ≤ C) (hk : 1 ≤ K)
    (h a : ℝ) :
    let P := panel t s u R h x
    let B := Source.Gate.scale t s u x
    R^3 * (Angular.magnitude P * (K * Final.Moment.mixedScale a B (width s)
      (Profile.span s) (1/40) C) * P.loss B / P.factor) ≤
        total s C K a * weight s u R x := by
  intro P B
  have hp := zero_lt_one.trans_le hc
  have hK := zero_lt_one.trans_le hk
  have hl := one_pos.trans_le (Profile.span_one e.curve)
  have hw := width_pos e.curve
  have hr := e.active
  have hv := e.positive_speed
  have hi : 0 < B := hw.trans_le (e.scale_lower ht.1)
  have hf : 0 < P.factor := by
    have ha := e.positive_extent
    have hj := J_pos e.curve.le x e.time.1
    change 0 < (extent s u R*(exp t * J s x u))^3
    positivity
  have hm : 0 < Angular.magnitude P := by
    have hx := e.center
    have hd := D_pos e.curve.le x
    have hs := e.curve
    have hj := J_pos e.curve.le x e.time.1
    simp only [P,panel,Angular.magnitude]
    positivity
  have hu : 0 < P.loss B := by
    unfold P B
    rw [e.loss_eq]
    have ha := e.positive_extent
    positivity
  have hR := e.positive
  have h₁ := powers hr.le hw (min_le_left ..) (e.scale_lower ht.1) (e.scale_upper ht.2)
  let T := a^2*(B^2)⁻¹*(C*Profile.span s^C)
  have he : 0 ≤ T := by unfold T; positivity
  have h₂ : Final.Moment.mixedScale a B (width s) (Profile.span s) (1/40) C ≤
      T * (width s^2*((exp 1+1)*reserve (length s ‖x‖))) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ he)
    unfold Final.Moment.mixedScale T B
    ring
  have h₃ := e.loss_le t h
  have hz := (one_pos.trans_le (reserve_one hr.le))
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ hK.le) hm.le) h₃ hu.le (by positivity)) hf.le)
        (pow_pos hR 3).le).trans ?_
  let V := K*a^2*(C*Profile.span s^C)*(exp 1+1)*reserve (length s ‖x‖)*
      (10^22:ℝ)^(1/8:ℝ)*thin (length s ‖x‖*speed u (Q s x))
  have he' : 0 ≤ V := by unfold V thin; positivity
  have h₄ := e.coefficient t h
  have h₅ : R^3 * Angular.magnitude P * (B^2)⁻¹ * width s^2 / P.factor ≤
      (width s)⁻¹ * radialCost s u R x := by
    refine h₄.le.trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_pos (inv_pos.mpr hw) e.angular_pos).le
      (width_curve e.curve)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h₅ he').trans_eq ?_)
  · unfold V T P B
    ring
  unfold V weight total
  ring

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
