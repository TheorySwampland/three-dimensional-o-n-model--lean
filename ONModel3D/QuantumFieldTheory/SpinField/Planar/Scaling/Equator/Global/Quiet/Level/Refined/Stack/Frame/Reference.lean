module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Parameter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The unperturbed slope in the two-marker chart depends only on the
spherical radius and the chord length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}
namespace Input


private theorem ratio (o R c : ℝ) :
    let r := arctan (o*(R+c)/2)+arctan (o*(R-c)/2)
    (1+o^2*(c^2-R^2)/4)*sin r = o*R*cos r := by
  dsimp only
  simp only [sin_add,cos_add,sin_arctan,cos_arctan]
  ring

variable (i : Input C D) {r : ℝ}

theorem ref_formula (r : ℝ) :
    i.distance r * sin (radialSize i.θ i.g r) = i.radius r * cos (radialSize i.θ i.g r) :=
  ratio (i.zoom r) (i.g.radius r) ‖i.g.center r‖

theorem ref_equation (ha : i.a ≤ 1/10000) (r : ℝ) :
    i.refSq r * i.chordHeight^2 =
      (i.radius r)^2 * (1-i.a^2)-(i.distance r)^2*i.a^2 := by
  have hp : 0 < 1-i.a^2 := by linarith only [pow_le_pow_left₀ i.chord.1.le ha 2]
  have hh : 0 < i.chordHeight := Real.sqrt_pos.mpr hp
  have ht : i.chordHeight^2 = 1-i.a^2 := Real.sq_sqrt hp.le
  rw [refSq,foot,sub_mul,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hh.ne'),ht]
  ring

theorem ref_pos : Positive (basis C D) refSq := by
  refine ⟨1/1000,by norm_num,?_⟩
  filter_upwards [short_event] with j hj r hr
  have hc := pow_le_pow_left₀ (norm_nonneg _) (j.wide.small r hr) 2
  have hz := pow_le_pow_left₀ (zero_le_one.trans (j.zoomed hr).1) (j.zoomed hr).2 2
  have hv := pow_le_pow_left₀ (le_trans (by norm_num) (j.wide.size r hr).1)
    (j.wide.size r hr).2 2
  have hd : |j.distance r| ≤ 2 := by
    rw [distance,offset,abs_le]
    constructor
    · linarith only [mul_le_mul hz hv (sq_nonneg _) (by norm_num),
        mul_nonneg (sq_nonneg (j.zoom r)) (sq_nonneg ‖j.g.center r‖)]
    linarith only [mul_le_mul hz hc (sq_nonneg _) (by norm_num),
      mul_nonneg (sq_nonneg (j.zoom r)) (sq_nonneg (j.g.radius r))]
  have ha := pow_le_pow_left₀ j.chord.1.le hj 2
  have hq : 0 < 1-j.a^2 := by linarith only [ha]
  apply le_of_mul_le_mul_right _ (show 0 < j.chordHeight^2 from
    sq_pos_of_pos (Real.sqrt_pos.mpr hq))
  rw [j.ref_equation hj,chordHeight,Real.sq_sqrt hq.le]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  linarith only [mul_le_mul hh ha (sq_nonneg _) (by norm_num),ha,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (j.radius_lb hr) 2) hq.le]

theorem ref_pitch (hr : r ∈ widths) (ha : i.a ≤ 1/10000) (hy : 0 < i.refSq r) :
    i.foot r / √(i.refSq r) = pitch i.a (radialSize i.θ i.g r) := by
  let t := radialSize i.θ i.g r
  have hs : 0 < sin t := by
    have ht : |t-r| ≤ 1/1000 := i.radial r hr
    exact sin_pos_of_pos_of_lt_pi (by linarith only [(abs_le.mp ht).1,hr.1])
      (by linarith only [(abs_le.mp ht).2,hr.2,pi_gt_three])
  have hp : 0 < i.radius r := lt_of_lt_of_le (by norm_num) (i.radius_lb hr)
  have hk : 0 < i.chordHeight := Real.sqrt_pos.mpr (by
    linarith only [pow_le_pow_left₀ i.chord.1.le ha 2])
  have he : i.distance r * sin t = i.radius r * cos t := i.ref_formula r
  have hw : (i.chordHeight * √(i.refSq r)*sin t / i.radius r)^2 = sin t^2-i.a^2 := by
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hy.le,mul_comm (i.chordHeight^2),
      i.ref_equation ha,div_eq_iff (pow_ne_zero 2 hp.ne')]
    have hv := congrArg (fun x : ℝ => x^2) he
    rw [mul_pow,mul_pow] at hv
    linear_combination -(i.a^2)*hv-(i.a^2*i.radius r^2)*(sin_sq_add_cos_sq t)
  change i.foot r / _ = cos t / √(sin t^2-i.a^2)
  rw [← hw,Real.sqrt_sq (by positivity),foot]
  field_simp
  exact he.trans (mul_comm ..)

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
