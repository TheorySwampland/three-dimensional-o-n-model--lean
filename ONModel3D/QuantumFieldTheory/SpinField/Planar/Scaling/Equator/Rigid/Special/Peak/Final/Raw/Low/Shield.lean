module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Keep the screening order separate from the polynomial losses.
The cutoff radius controls both the moment estimate and the
angular density uniformly on a fixed annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open Raw.Radial (Region Variables speed length panel)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

def shield (C ℓ R : ℝ) (m : ℕ) :=
  ((1+20*R)^2)^C * (10^10:ℝ)^m / ℓ^m

theorem shield_pos (hr : 0 < R) (hl : 0 < ℓ) (C : ℝ) (m : ℕ) :
    0 < shield C ℓ R m := by unfold shield; positivity

theorem shield_cost (e : Raw.Radial.Region s u R x) (hs : s ≤ 1) (hr : ℓ ≤ 10^7 * R)
    (hl : 0 < ℓ) (hu : ℓ ≤ Profile.span s) (hc : 1 ≤ C) (hk : 1 ≤ K)
    (t h a ε : ℝ) (m : ℕ) :
    let B := Source.Gate.scale t s u x
    let S := K*Final.Moment.mixedScale a B (Source.Gate.width s) (Profile.span s) (1/40) C
    Cost m C K ε (1/40) a B (panel t s u R h x) (S * shield C ℓ R m) := by
  intro B S v hv
  have hw := width_one e.curve hs
  have hb : 0 < B :=
    mul_pos (mul_pos (exp_pos _) (width_pos e.curve)) (U_pos e.curve.le _ _)
  have hp := e.variables.unit
  have hC := zero_lt_one.trans_le hc
  have hK := zero_lt_one.trans_le hk
  have hS : 0 ≤ S := by unfold S Final.Moment.mixedScale; rw [hw]; positivity
  have hh := hv.2.2 hw (eligible e hs t h)
  change |v| ≤ S * (_ * _)^C / min _ (Profile.span s)^m at hh
  rw [e.origin_depth,e.probe,length,hw,div_one] at hh
  have hx := e.center
  have he := spacing e.variables
  rw [length,hw,div_one] at he
  have ht := e.positive_speed
  let d := 1+‖x‖*u
  let y := 1+‖x‖*speed u (Q s x)
  have hd : 0 < d := by unfold d; have := e.time.1; positivity
  have hy : 0 < y := by unfold y; positivity
  have h₁ : ℓ/10^10 ≤ min y (Profile.span s) := by
    have hz : ℓ/10^9 ≤ min ‖x‖ (Profile.span s) := by
      exact le_min (by linarith only [hr,e.radial.1,hl]) (by linarith only [hu,hl])
    unfold y
    exact le_min (by linarith only [hz,he,hl]) (by linarith only [hu,hl])
  have h₂ : d*y ≤ (1+20*R)^2 := by
    have hv : 0 < 1+20*R := by have := e.positive; positivity
    rw [sq]
    exact mul_le_mul (add_le_add_right ((mul_le_of_le_one_right hx.le e.time.2).trans
      e.radial.2) 1) (add_le_add_right ((mul_le_of_le_one_right hx.le e.variables.slow).trans
        e.radial.2) 1) hy.le hv.le
  refine hh.trans ?_
  unfold shield
  have h₃ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ℓ/10^10) h₁ m
  refine (div_le_div₀ (by have := e.positive; positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hd hy).le h₂ hC.le) hS)
    (by positivity) h₃).trans_eq ?_
  rw [div_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
