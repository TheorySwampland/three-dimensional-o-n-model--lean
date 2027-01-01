module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the more economical of the source-center and test-center
prices. The choice depends only on the annular coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u R q a r L : ℝ} {x : Point 2}

def choice (C r u q : ℝ) :=
  if r ≤ 1 then 1 else
    if 1 ≤ r*u then (1+r*u)^(-(3:ℝ))
    else (2:ℝ)^C*(1+r*speed u q)^(-(12/5:ℝ))

def budget (L C : ℝ) :=
  48*20 + 6*(5*L^2)^6*(4*L^2)*20 + (2:ℝ)^C*(12*(8*L^2)^3)*10^8

theorem budget_pos (L C : ℝ) : 0 < budget L C := by unfold budget; positivity

namespace Variables

variable {n : ℝ} (h : Variables L u q r)
include h

theorem choice_pos (C : ℝ) : 0 < choice C r u q := by
  have hp := h.moving
  have hr := h.positive
  have hu := h.time.1
  unfold choice
  split
  · exact one_pos
  split <;> positivity

theorem compare (b : Between r n) (C : ℝ) :
    amount r u q * choice C r u q ≤ budget L C * envelope n u := by
  have he := envelope_pos b.positive h.time.1
  have hc := h.unit
  have hu := h.time.1
  unfold choice budget
  split
  next hr =>
    rw [mul_one]
    refine (h.near hr).trans ((mul_le_mul_of_nonneg_left (b.near h.positive hr hu)
      (by norm_num : (0:ℝ) ≤ 48)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      he.le
  next hr =>
    have hp := le_of_not_ge hr
    split
    next hd =>
      refine (h.outer hp hd).trans ((mul_le_mul_of_nonneg_left (b.high hp hu)
        (by positivity)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
        he.le
    next hd =>
      rw [mul_left_comm]
      have hv := (h.central hp (le_of_not_ge hd)).trans
        (mul_le_mul_of_nonneg_left (b.central hp hu) (by positivity))
      refine (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ (2:ℝ)^C)).trans ?_
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.le

end Variables

namespace Region

variable (e : Region s u R x)
include e

theorem origin_depth (t h : ℝ) :
    Final.Moment.depth (panel t s u R h x).originAt = 1+length s ‖x‖*u := by
  change 1+‖-(u/Source.Gate.width s) • x‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg e.time.1 (width_pos e.curve).le),
    length]
  ring

theorem probe (t h : ℝ) :
    Final.Moment.depth (Patch.mark (panel t s u R h x) (Source.Gate.scale t s u x)) =
      1+length s ‖x‖*speed u (Q s x) := by
  rw [Final.Moment.depth,e.mark,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (div_pos e.positive_speed (width_pos e.curve)),length]
  ring

theorem choice_cost {m : ℕ} {C K ε : ℝ} (hc : 1 ≤ C) (hk : 1 ≤ K) (he : 0 < ε)
    (t h a : ℝ) :
    let B := Source.Gate.scale t s u x
    Cost m C K ε (1/40) a B (panel t s u R h x)
      (K*Final.Moment.mixedScale a B (Source.Gate.width s) (Profile.span s) (1/40) C *
        choice C (length s ‖x‖) u (Q s x)) := by
  intro B v hv
  let S := K*Final.Moment.mixedScale a B (Source.Gate.width s) (Profile.span s) (1/40) C
  have hb : 0 < B := mul_pos (mul_pos (exp_pos _) (width_pos e.curve)) (U_pos e.curve.le _ _)
  have hw := width_pos e.curve
  have hl := one_pos.trans_le (Profile.span_one e.curve)
  have hC := zero_lt_one.trans_le hc
  have hK := zero_lt_one.trans_le hk
  have hs : 0 ≤ S := by unfold S Final.Moment.mixedScale; positivity
  have hr := e.active
  have hh := e.variables.moving
  have hu := e.time.1
  have hp : 1 ≤ 1+length s ‖x‖*u := le_add_of_nonneg_right (mul_nonneg hr.le hu)
  have h₁ : |v| ≤ S*(1+length s ‖x‖*u)^(-3-ε) := by rw [← e.origin_depth t h]; exact hv.1
  have h₂ : |v| ≤ S*(1+length s ‖x‖*u)^C*(1+length s ‖x‖*speed u (Q s x))^(-(12/5:ℝ)) :=
    by rw [← e.origin_depth t h,← e.probe t h]; exact hv.2.1
  change |v| ≤ S*choice _ _ _ _
  unfold choice
  split
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      (rpow_le_one_of_one_le_of_nonpos hp (by linarith only [he])) hs)
  split
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hp (by linarith only [he])) hs)
  next h =>
    rw [← mul_assoc]
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (by linarith only [h]) hC.le) hs) (by positivity))

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
