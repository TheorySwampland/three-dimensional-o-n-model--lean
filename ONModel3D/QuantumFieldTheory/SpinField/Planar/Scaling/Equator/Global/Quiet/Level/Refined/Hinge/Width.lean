module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Wide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reference disk retains its exact spherical angular radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

theorem scaled_base (ht : θ ∈ belt) (hr : r ∈ widths) :
    Level.orbit (θ,r)*base θ r = 2*sin r/(cos r+1) := by
  have hs := Latitude.sin_pos_belt ht
  have hc := Latitude.sum_pos ht hr
  have hu : 0 < cos r+1 := by linarith only [Aim.cos_width hr]
  rw [base,Bow.Fan.size,Bow.Fan.scale,cos_zero,Level.orbit]
  dsimp only
  field_simp

theorem circle_angle (ht : θ ∈ belt) (hr : r ∈ widths) :
    radialSize θ (circle θ) r = r := by
  have hp : -(π/2) < r/2 := by linarith only [hr.1,pi_gt_three]
  have hq : r/2 < π/2 := by linarith only [hr.2,pi_gt_three]
  have hn := cos_pos_of_mem_Ioo (show r/2 ∈ Ioo (-(π/2)) (π/2) from ⟨hp,hq⟩)
  have hx : 2*sin r/(cos r+1)/2 = tan (r/2) := by
    have h₁ := sin_two_mul (r/2)
    have h₂ := cos_two_mul (r/2)
    rw [show 2*(r/2) = r by ring] at h₁ h₂
    rw [h₁,h₂,sub_add_cancel,tan_eq_sin_div_cos]
    field_simp
  rw [radialSize,circle_center,circle_radius,norm_zero,add_zero,sub_zero,
    scaled_base ht hr,hx,arctan_tan hp hq,add_halves]

theorem circle_wide (ht : θ ∈ belt) : Wide θ (circle θ) := by
  constructor
  · intro r hr
    dsimp only [circle,line]
    rw [dist_line,abs_of_nonneg (by linarith only [(base_range ht hr).1])]
    ring
  · intro r hr s hs he
    rw [circle_angle ht hs,circle_angle ht hr]
    linarith only [he]
  · intro r hr s hs
    rw [circle_angle ht hs,circle_angle ht hr,Real.dist_eq]
    linarith only [abs_nonneg (r-s)]
  · intro r _
    rw [circle_center,norm_zero]
    norm_num
  intro r hr
  rw [circle_radius]
  exact (base_growing ht).bounds _ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
