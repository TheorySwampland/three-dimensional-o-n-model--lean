module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Choice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Artificial contacts along the old circular rim. A unit pair
selects the meridian coordinate and the depth below the horizontal plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

structure Axis where
  u : ℝ
  v : ℝ
  unit : u^2+v^2=1
  pos : 0 < v

namespace Axis

variable (a : Axis) (θ r k : ℝ) (y : Space)

def radial (θ : ℝ) (y : Space) := a.u * meridianNormal θ y - a.v * y 2

def frame :=
  (Turn.longitude (cos k) (sin k) (cos_sq_add_sin_sq k)).frame
    ((Turn.meridian (cos θ) (sin θ) (cos_sq_add_sin_sq θ)).frame
      ((Turn.longitude a.u (-a.v) (by rw [neg_sq,a.unit])).frame
        (meridianFrame (e := 1) (by norm_num) r)))

def old := Pivot.backward (a.frame θ r 0)

theorem base_zero :
    (a.frame θ r k).base 0 = cos θ * cos r - sin θ * (a.u * sin r) := by
  change cos θ * cos r - sin θ * (a.u * sin r - -a.v * 0) = _
  ring

theorem base_one :
    (a.old θ r).base 1 = sin θ * cos r + cos θ * (a.u * sin r) := by
  change cos 0 * (sin θ * cos r + cos θ * (a.u * sin r - -a.v * 0)) -
    sin 0 * (-a.v * sin r + a.u * 0) = _
  simp

theorem base_two : (a.old θ r).base 2 = -(a.v * sin r) := by
  change sin 0 * (sin θ * cos r + cos θ * (a.u * sin r - -a.v * 0)) +
    cos 0 * (-a.v * sin r + a.u * 0) = _
  simp

theorem axis_dot : ⟪(a.old θ r).base,y⟫ =
    cos r * altitude θ 0 y + sin r * a.radial θ y := by
  rw [dot,Matrix.vec3_dotProduct]
  rw [add_assoc]
  change (a.old θ r).base 0 * y 0 + ((a.old θ r).base 1 * y 1 +
    (a.old θ r).base 2 * y 2) = _
  rw [base_one,base_two]
  change (a.frame θ r 0).base 0 * y 0 + _ = _
  rw [base_zero,altitude,east,cos_zero,sin_zero,radial,meridianNormal]
  ring

theorem axis_score (hr : sin r ≠ 0) :
    (a.frame θ r k).score (bend r) y = (altitude θ k y - cos r)/sin r := by
  rw [Frame.score_eq,bend,altitude,east,dot,dot,Matrix.vec3_dotProduct,Matrix.vec3_dotProduct]
  simp only [frame,Turn.frame,Turn.longitude,Turn.meridian,meridianFrame,
    triple_zero,triple_one,triple_two]
  field_simp
  linear_combination (cos θ*y 0+sin θ*(cos k*y 1+sin k*y 2)) * sin_sq_add_cos_sq r

theorem axis_coord : coord (a.frame θ r k) y =
    -(a.v * (cos θ * east k y - sin θ * y 0) + a.u * northward k y) := by
  have hs : skew (meridianFrame (e := 1) (by norm_num) r).normal
      (meridianFrame (e := 1) (by norm_num) r).base = triple 0 0 (-1) := by
    apply space_ext <;> simp only [skew_zero,skew_one,skew_two,meridianFrame,triple_zero,
      triple_one,triple_two] <;> first | ring1 | linear_combination -sin_sq_add_cos_sq r
  rw [coord,Frame.tangent,real_inner_smul_left]
  unfold frame
  simp only [Turn.frame,Turn.oriented,hs]
  rw [dot,Matrix.vec3_dotProduct]
  simp only [Turn.longitude,Turn.meridian,meridianFrame,triple_zero,triple_one,triple_two,
    east,northward]
  ring

theorem old_coord : coord (a.old θ r) y = a.v * meridianNormal θ y + a.u * y 2 := by
  rw [old,coord,Pivot.backward_tangent,inner_neg_left,← coord,axis_coord]
  simp [meridianNormal,east,northward]

theorem split : meridianNormal θ y = a.u*a.radial θ y + a.v*coord (a.old θ r) y := by
  rw [old_coord,radial]
  linear_combination -meridianNormal θ y * a.unit

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
