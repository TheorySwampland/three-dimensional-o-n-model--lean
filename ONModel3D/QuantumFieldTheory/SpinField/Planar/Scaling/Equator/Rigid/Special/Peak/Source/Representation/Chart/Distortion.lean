module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the support of the transformed test, the physical power singularity is controlled by the chord at the first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

open Variation (major)
open Cap (singular singular_nonneg)
variable {v : Point 2} {f g : Point 2 → ℝ}

def factor (r : ℝ) := (r^2/4)^(-(13/8:ℝ))

theorem factor_pos (hr : 0 < r) : 0 < factor r := by unfold factor; positivity

theorem distance (hr : 0 < r) (x v : Point 2) :
    ‖r • (x-v)‖^(-(13/4:ℝ)) ≤ factor r * singular (chord v x) := by
  by_cases he : x = v
  · simp [he,Cap.chord_self,singular,zero_rpow (by norm_num : -(13/8:ℝ) ≠ 0),
      zero_rpow (by norm_num : -(13/4:ℝ) ≠ 0)]
  have hn := Cap.chord_positive (Ne.symm he)
  have ht : chord v x ≤ 4*‖x-v‖^2 := by
    rw [Cap.chord_comm,chord]
    refine (div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))).trans ?_
    linarith only [pow_le_pow_left₀ (show 0 ≤ radius (x-v) from sqrt_nonneg _)
      (Collision.Ring.radius_le_two_norm (x-v)) 2]
  have hh : r^2/4*chord v x ≤ ‖r • (x-v)‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg r)]
  have ha := rpow_le_rpow_of_nonpos (mul_pos (by positivity : 0 < r^2/4) hn)
    hh (by norm_num : -(13/8:ℝ) ≤ 0)
  rwa [← rpow_two,← rpow_mul (norm_nonneg _),show 2*(-(13/8:ℝ)) = -(13/4) by norm_num,
    mul_rpow (by positivity : 0 ≤ r^2/4) hn.le] at ha

theorem distortion (hr : 0 < r) (hp : p ≠ 0) {R : ℝ} (hw : ∀ y, g y ≠ 0 → ‖y‖ ≤ R)
    (he : ∀ y, y ≠ p → g (turn p y) = f y) (z : Point 2) (hx : x ≠ p) :
    major (transfer (turn p 0) r g) (r • (x-turn p 0)) ≤
      factor r * floor R * (sphereDensity 3 x * bill z f (turn p x)) := by
  rw [major,transfer_eq hr]
  by_cases hg : g x = 0
  · rw [hg,abs_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (factor_pos hr).le (floor_pos _).le)
      (mul_nonneg (sphereDensity_pos ..).le (bill_pos ..))
  have hb : |g x| *singular (chord (turn p 0) x) ≤ bill z f (turn p x) := by
    have hh := he (turn p x) (turn_ne hx)
    rw [turn_twice] at hh
    rw [bill,← hh,← chord_turn hp.symm (turn_ne hx),turn_twice]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (singular_nonneg ..)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (distance hr _ _) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  have hm := le_mul_of_one_le_left (bill_pos z f (turn p x)) (floor_cost (hw _ hg))
  exact (mul_le_mul_of_nonneg_left (hb.trans hm) (factor_pos hr).le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
