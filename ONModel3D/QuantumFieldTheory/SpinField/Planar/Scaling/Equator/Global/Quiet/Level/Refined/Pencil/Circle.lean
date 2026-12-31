module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Project the two spherical planes to disks with explicit centers and radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def pole (A B K : ℝ) : ℂ := ⟨0,2*B/(A+K)⟩

theorem on_plane {A B K L : ℝ} (hD : 0 < A+K) (he : A^2+B^2 = K^2+L^2) :
    (A*stereo w 0+B*stereo w 2-K)*(4+‖w‖^2) =
      (A+K)*((2*L/(A+K))^2-dist w (pole A B K)^2) := by
  rw [stereo_zero,stereo_two,Complex.dist_eq,Complex.sq_norm (w - _),Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  simp only [pole,sub_zero]
  field_simp
  rw [Complex.sq_norm,Complex.normSq_apply]
  linear_combination 4*he

theorem projected {A B K L : ℝ} (hD : 0 < A+K) (hl : 0 < L)
    (he : A^2+B^2 = K^2+L^2) :
    K < A*stereo w 0 + B*stereo w 2 ↔ w ∈ ball (pole A B K) (2*L/(A+K)) := by
  rw [← sub_pos,← mul_pos_iff_of_pos_right (by positivity : 0 < 4+‖w‖^2),on_plane hD he,
    mul_pos_iff_of_pos_left hD,sub_pos,sq_lt_sq₀ dist_nonneg (by positivity),mem_ball]

def center (a r u : ℝ) := pole (axis a r u) (tilt a r u) (floorAt a u)
def size (a r u : ℝ) := 2*(level a*sin u)/(axis a r u+floorAt a u)

namespace Plane

theorem denom (d : Plane a r u) : axis a r u+floorAt a u ∈ Icc (183/100) 2 := by
  have h := floor_range d.small d.angle
  constructor <;> linarith only [h.1,h.2,d.axis_range.1,d.axis_range.2]

theorem den_pos (d : Plane a r u) : 0 < axis a r u + floorAt a u :=
  lt_of_lt_of_le (by norm_num) d.denom.1

theorem unit (d : Plane a r u) : axis a r u^2 + tilt a r u^2 =
    floorAt a u^2 + (level a*sin u)^2 := by
  rw [axis_unit d.small d.angle,floorAt]
  linear_combination -level a^2 * sin_sq_add_cos_sq u

theorem height (d : Plane a r u) : level a*sin u ∈ Icc (44/100) (53/100) := by
  have h := d.small.level_bounds
  have k := d.angle.sin_range
  exact ⟨(by norm_num : (44:ℝ)/100 ≤ 999/1000*(45/100)).trans
    (mul_le_mul h.1 k.1 (by norm_num) (by linarith only [h.1])),
    (mul_le_of_le_one_left (show 0 ≤ sin u by linarith only [k.1]) h.2).trans k.2⟩

theorem disk (d : Plane a r u) : cap a r u = ball (center a r u) (size a r u) := by
  ext z
  rw [membership d.small d.angle]
  exact projected d.den_pos (by linarith only [d.height.1]) d.unit

theorem size_range (d : Plane a r u) : size a r u ∈ Icc (44/100) (58/100) := by
  rw [size,mem_Icc,le_div_iff₀ d.den_pos,div_le_iff₀ d.den_pos]
  constructor <;> linarith only [d.denom.1,d.denom.2,d.height.1,d.height.2]

theorem center_bound (d : Plane a r u) : ‖center a r u‖ ≤ 1/100 := by
  have h : ‖center a r u‖ = |2*tilt a r u/(axis a r u+floorAt a u)| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,sq_abs,center,pole]
    simp [sq]
  rw [h,abs_div,abs_of_pos d.den_pos,div_le_iff₀ d.den_pos,abs_mul,abs_of_pos two_pos]
  linarith only [d.tilt_bound,d.denom.1]

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
