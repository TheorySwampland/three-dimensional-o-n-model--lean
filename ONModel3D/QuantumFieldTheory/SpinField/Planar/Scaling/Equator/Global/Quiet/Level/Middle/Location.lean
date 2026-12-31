module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the artificial contact a little ahead of the next
undisclosed interval. Its entire comparison disk lies on the moving
part of the circular boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

variable {θ r q w t : ℝ} {a : Axis} {y : Space}

theorem Axis.u_bound (a : Axis) : |a.u| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
  linarith only [a.unit,sq_nonneg a.v]

theorem Axis.v_bound (a : Axis) : a.v ≤ 1 := by
  rw [← sq_le_sq₀ a.pos.le zero_le_one]
  linarith only [a.unit,sq_nonneg a.u]

structure Location (a : Axis) (θ r q w t : ℝ) : Prop extends Scale q w where
  angle : θ ∈ belt
  radius : r ∈ widths
  at_site : a.u * sin r = t + 2*stride q w
  depth : q/3 ≤ a.v * sin r

theorem locate (h : Scale q w) (ht : θ ∈ belt) (hr : r ∈ widths)
    (hl : -sin r + q^2 ≤ t) (hu : t ≤ sin r - q^2) :
    ∃ a : Axis, Location a θ r q w t := by
  have hs : 0 < sin r := by linarith only [(radius_bounds hr).1]
  let u := (t + 2*stride q w)/sin r
  have he : u * sin r = t + 2*stride q w := div_mul_cancel₀ _ hs.ne'
  have hi : |u * sin r| ≤ sin r - q^2/2 := by
    rw [he]
    exact abs_le.mpr ⟨by linarith only [hl,h.inc,sq_nonneg q],by linarith only [hu,h.inside,sq_nonneg q]⟩
  have hd : (q/3)^2 ≤ (1-u^2)*sin r^2 := by
    have hm := mul_le_mul_of_nonneg_left
      (show q^2/2 ≤ sin r - |u*sin r| by linarith only [hi]) (show 0 ≤ sin r + |u*sin r| by positivity)
    have hv := mul_le_mul_of_nonneg_left
      (show 2/5 ≤ sin r + |u*sin r| from (radius_bounds hr).1.trans (le_add_of_nonneg_right (abs_nonneg _)))
      (sq_nonneg q)
    linarith only [hm,hv,sq_abs (u*sin r),sq_nonneg q]
  have hv := pos_of_mul_pos_left ((sq_pos_of_pos (div_pos h.positive (by norm_num))).trans_le hd)
    (sq_nonneg _)
  refine ⟨⟨u,√(1-u^2),by rw [sq_sqrt hv.le]; ring,sqrt_pos.mpr hv⟩,h,ht,hr,he,?_⟩
  change q/3 ≤ √(1-u^2)*sin r
  rw [← sq_le_sq₀ (div_nonneg h.positive.le (by norm_num)) (by positivity),mul_pow,sq_sqrt hv.le]
  exact hd

namespace Location

variable (h : Location a θ r q w t)
include h

theorem sin_pos : 0 < sin r := by linarith only [(radius_bounds h.radius).1]

theorem visible (k : ℝ) : -(3/4:ℝ) ≤ (a.frame θ r k).base 0 := by
  rw [Axis.base_zero]
  have hc := (abs_mul (cos θ) (cos r)).trans_le (mul_le_of_le_one_right
    (abs_nonneg _) (abs_cos_le_one _))
  have hu : |sin θ * (a.u * sin r)| ≤ 52/100 := by
    rw [abs_mul,abs_mul,abs_of_pos h.sin_pos]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) h.sin_pos.le) (abs_sin_le_one _)).trans
      ((mul_le_of_le_one_left h.sin_pos.le a.u_bound).trans (radius_bounds h.radius).2.1)
  linarith only [(abs_le.mp hc).1,(belt_bounds h.angle).1,(abs_le.mp hu).2]

theorem local_window (hy : ‖y-(a.old θ r).base‖ < 4*w) :
    q/4 < -y 2 ∧ -y 2 ≤ 3/5 ∧ 2/3 ≤ y 1 := by
  have hi (i) : |y i - (a.old θ r).base i| < 4*w := (component _ i).trans_lt hy
  have hx := hi 2
  have hz := hi 1
  rw [Axis.base_two] at hx
  rw [Axis.base_one] at hz
  have hv := mul_le_of_le_one_left h.sin_pos.le a.v_bound
  have hp := mul_le_mul_of_nonneg_left (radius_bounds h.radius).2.2 (sin_pos_belt h.angle).le
  have ha : |cos θ * (a.u * sin r)| ≤ 1/50 := by
    rw [abs_mul,abs_mul,abs_of_pos h.sin_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_left h.sin_pos.le a.u_bound).trans (sin_le_one _))).trans
        (belt_bounds h.angle).1
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  exact ⟨by linarith only [h₂,h.depth,h.narrow,h.wide],
    by linarith only [h₁,hv,(radius_bounds h.radius).2.1,h.tiny],
    by linarith only [(abs_lt.mp hz).1,(abs_le.mp ha).1,hp,(belt_bounds h.angle).2,h.tiny]⟩

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
