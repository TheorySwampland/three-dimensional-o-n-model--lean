module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Anchor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outermost point of each member of the pencil carries its exact spherical frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def vertical (c s : ℝ) (h : c^2+s^2 = 1) : Frame where
  base := triple c 0 s
  normal := triple (-s) 0 c
  hand := 1
  bb := by
    rw [dot,Matrix.vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    linarith only [h]
  nn := by
    rw [dot,Matrix.vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    linarith only [h]
  bn := by
    rw [dot,Matrix.vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    ring
  hh := one_pow _

def abscissa (a r u : ℝ) := (cos u*axis a r u-sin u*tilt a r u)/level a
def ordinate (a r u : ℝ) := (sin u*axis a r u+cos u*tilt a r u)/level a

namespace Plane

theorem level_pos (d : Plane a r u) : 0 < level a :=
  lt_of_lt_of_le (by norm_num) d.small.level_bounds.1

theorem sin_pos (d : Plane a r u) : 0 < sin u := lt_of_lt_of_le (by norm_num) d.angle.sin_range.1

theorem circle (d : Plane a r u) : abscissa a r u ^ 2 + ordinate a r u ^ 2 = 1 := by
  rw [abscissa,ordinate,div_pow,div_pow,← add_div,div_eq_iff (pow_pos d.level_pos 2).ne']
  calc
    _ = (cos u^2+sin u^2)*(axis a r u^2+tilt a r u^2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq,axis_unit d.small d.angle]

def frame (d : Plane a r u) := vertical _ _ d.circle

theorem score (d : Plane a r u) (x : Space) :
    d.frame.score (Tip.bend u) x = mark a r u x/(level a*sin u) := by
  have hd := d.level_pos
  have hs := d.sin_pos
  rw [Frame.score_eq,Tip.bend,dot,dot,Matrix.vec3_dotProduct,Matrix.vec3_dotProduct]
  simp only [frame,vertical,triple_zero,triple_one,triple_two,abscissa,ordinate,mark,floorAt]
  field_simp
  linear_combination (axis a r u*x 0 + tilt a r u*x 2) * sin_sq_add_cos_sq u

theorem inner (d : Plane a r u) :
    radial r d.frame.base * level a = cos u^2 + sin u*depth a u := by
  have hd := d.level_pos
  simp only [radial,frame,vertical,triple_zero,triple_two,abscissa,ordinate,axis,tilt]
  field_simp
  linear_combination (cos u^2 + sin u*depth a u)*sin_sq_add_cos_sq r

theorem center_near (d : Plane a r u) : ‖d.frame.base-reference r‖ ≤ 2*a := by
  have hv : 1-2*a^2 ≤ radial r d.frame.base := by
    have ht := d.small.loss_bounds d.angle
    have hk := mul_le_of_le_one_right ht.1 (sin_le_one u)
    unfold loss at hk ht
    apply le_of_mul_le_mul_right _ d.level_pos
    linarith only [d.inner,sin_sq_add_cos_sq u,hk,ht.2,
      mul_le_of_le_one_right (show 0 ≤ 1-2*a^2 by linarith only [d.small.squared])
        d.small.level_bounds.2]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le d.small.1.le),norm_sub_sq_real,
    Frame.norm_base,reference_norm,radial_dot]
  linarith only [hv]

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
