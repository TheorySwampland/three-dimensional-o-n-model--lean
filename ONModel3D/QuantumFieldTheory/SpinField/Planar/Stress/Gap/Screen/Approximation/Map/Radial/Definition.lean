module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! # Two continuum placements for the radial comparison -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Insertion.Radial (inv_ne inv_twice inv_radius inv_continuousAt)
open scoped Topology

namespace Transport

variable {K : Kernel 2} {Δ a A h : ℝ} {F : Point 2 → Point 2} {φ : Point 2 → ℝ}
    {x y : Point 2}

/-- Reflection through the plane with third coordinate h. -/
abbrev plane := Shell.plane

def inner (A : ℝ) (x : Point 2) : Point 2 := A⁻¹ • x

def innerWeight (Δ A : ℝ) (_ : Point 2) : ℝ := (A⁻¹)^Δ

def outer (A h : ℝ) (x : Point 2) : Point 2 :=
  (h/A) • inversion (inner A (plane h x))

def outerWeight (Δ A h : ℝ) (x : Point 2) : ℝ :=
  ((h/A)^Δ * radius (inner A (plane h x)) ^ (-2*Δ)) * (A⁻¹)^Δ

theorem plane_add (h : ℝ) (x : Point 2) :
    plane h x = x + (2 * (h - x 2)) • axis 2 := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp [plane, Shell.plane, axis]
    ring
  · simp [plane, Shell.plane, axis, hi]

theorem plane_frame (h : ℝ) (x : Point 2) :
    plane h x = (Matrix.diagonal ![(1:ℝ),1,-1]).mulVec x + (2*h) • axis 2 := by
  rw [plane_add]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec_diagonal, axis]
  ring

theorem region_ne (hx : x ∈ region) : x ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 12).trans_le hx.1)

theorem inner_bounds (hA : 40 ≤ A) (hx : x ∈ region) :
    12 / A ≤ radius (inner A x) ∧ radius (inner A x) ≤ 36 / A := by
  have ha : 0 < A := by linarith
  rw [inner, radius_smul (inv_pos.mpr ha).le, ← div_eq_inv_mul]
  exact ⟨div_le_div_of_nonneg_right (hx.1.trans (Collision.norm_le_radius x)) ha.le,
    div_le_div_of_nonneg_right ((Collision.Ring.radius_le_two_norm x).trans
      (by linarith only [hx.2])) ha.le⟩

theorem inner_region (hA : 40 ≤ A) (hx : x ∈ region) :
    inner A x ≠ 0 ∧ radius (inner A x) < 1 := by
  have ha : 0 < A := by linarith
  exact ⟨smul_ne_zero (inv_pos.mpr ha).ne' (region_ne hx),
    (inner_bounds hA hx).2.trans_lt ((div_lt_one ha).mpr (by linarith))⟩

theorem plane_bounds (hh : 128 ≤ h) (hx : x ∈ region) :
    2*h - 18 ≤ radius (plane h x) ∧ radius (plane h x) ≤ 2*h + 36 := by
  constructor
  · have hx' : x 2 ≤ 18 := (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm x 2).trans hx.2))
    have hi : plane h x 2 = 2*h - x 2 := Function.update_self ..
    refine le_trans ?_ ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm (plane h x) 2).trans (Collision.norm_le_radius _))))
    rw [hi]
    exact sub_le_sub_left hx' _
  · have h0 : radius (plane h 0) = 2*h := by
      rw [plane_frame, Matrix.mulVec_zero, zero_add,
        radius_smul (by linarith : 0 ≤ 2*h)]
      simp [axis, radius, Pi.single_apply]
    have hd : radius (plane h x - plane h 0) = radius x := by
      rw [plane_frame, plane_frame, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub,
        radius_mulVec Shell.Plane.orthogonal, sub_zero]
    have hu := Shell.Plane.radius_sub (plane h x) (plane h 0)
    rw [hd,h0] at hu
    have hb : radius x ≤ 2 * ‖x‖ := Collision.Ring.radius_le_two_norm x
    linarith only [hu,hb,hx.2]

theorem plane_ne (hh : 128 ≤ h) (hx : x ∈ region) : plane h x ≠ 0 := by
  intro he
  have hb := (plane_bounds hh hx).1
  rw [he] at hb
  norm_num [radius] at hb
  linarith

theorem reflected_ne (hA : 40 ≤ A) (hh : 128 ≤ h) (hx : x ∈ region) :
    inner A (plane h x) ≠ 0 :=
  smul_ne_zero (inv_pos.mpr (show 0 < A by linarith)).ne' (plane_ne hh hx)

theorem outer_radius (hA : 40 ≤ A) (hh : 128 ≤ h) (hx : x ∈ region) :
    radius (outer A h x) = h / radius (plane h x) := by
  have ha : 0 < A := by linarith
  have hb : 0 < h := by linarith
  have hp := radius_pos (plane_ne hh hx)
  rw [outer, radius_smul (div_pos hb ha).le, inv_radius (reflected_ne hA hh hx), inner,
    radius_smul (inv_pos.mpr ha).le]
  field_simp

theorem outer_bounds (hA : 40 ≤ A) (hh : 128 ≤ h) (hx : x ∈ region) :
    1 / 3 ≤ radius (outer A h x) ∧ radius (outer A h x) ≤ 2 / 3 := by
  have hp := radius_pos (plane_ne hh hx)
  obtain ⟨hl,hu⟩ := plane_bounds hh hx
  rw [outer_radius hA hh hx, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

theorem outer_region (hA : 40 ≤ A) (hh : 128 ≤ h) (hx : x ∈ region) :
    outer A h x ≠ 0 ∧ radius (outer A h x) < 1 := by
  have ha : 0 < A := by linarith
  have hb : 0 < h := by linarith
  exact ⟨smul_ne_zero (div_pos hb ha).ne' (inv_ne (reflected_ne hA hh hx)),
    (outer_bounds hA hh hx).2.trans_lt (by norm_num)⟩

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
