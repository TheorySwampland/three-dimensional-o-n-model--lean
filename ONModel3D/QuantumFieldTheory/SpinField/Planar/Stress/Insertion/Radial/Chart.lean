module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
import UniqueCFT.Conformal.Kelvin.Test

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! From the open unit ball to positive time. The coordinate change is
inversion translated off the ball by one time unit, followed by a shift
by half a unit. Its time mirror is the image of spherical inversion. -/

theorem inv_twice (x : Point 2) : inversion (inversion x) = x :=
  UniqueCFT.Kelvin.inv_inv x

theorem inv_injective : Function.Injective (inversion (d := 2)) :=
  UniqueCFT.Kelvin.inv_bijective.1

theorem inv_ne {x : Point 2} (hx : x ≠ 0) : inversion x ≠ 0 :=
  mt UniqueCFT.Kelvin.inv_eq_zero.mp hx

theorem inv_radius {x : Point 2} (hx : x ≠ 0) : radius (inversion x) = (radius x)⁻¹ :=
  UniqueCFT.Kelvin.radius_inv hx

theorem inv_continuousAt {x : Point 2} (hx : x ≠ 0) :
    ContinuousAt inversion x := (UniqueCFT.Kelvin.inv_smooth hx).continuousAt

def axisTime : Point 2 := axis 0

@[simp] theorem axisTime_zero : axisTime 0 = 1 := by simp [axisTime, axis]

theorem radius_axisTime : radius axisTime = 1 := by
  simp [axisTime, axis, radius, Pi.single_apply]

theorem shift_sq (x : Point 2) :
    radius (x + axisTime) ^ 2 = radius x ^ 2 + 2 * x 0 + 1 := by
  rw [radius_sq, radius_sq, add_dotProduct, dotProduct_add, dotProduct_add]
  simp [axisTime, axis, Pi.single_apply, dotProduct]
  ring

theorem shift_ne {x : Point 2} (hx : radius x ≠ 1) : x + axisTime ≠ 0 := by
  intro h
  exact hx (by rw [eq_neg_of_add_eq_zero_left h, radius_neg, radius_axisTime])

def chart (x : Point 2) : Point 2 := inversion (x + axisTime) - (1 / 2 : ℝ) • axisTime

theorem chart_injective : Function.Injective chart := by
  intro x y h
  exact add_right_cancel (inv_injective (sub_left_inj.mp h))

theorem chart_positive {x : Point 2} (hx : radius x < 1) : 0 < chart x 0 := by
  have hp := sq_pos_of_pos (radius_pos (shift_ne hx.ne))
  simp only [chart, inversion, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    axisTime_zero]
  rw [sub_pos, ← div_eq_inv_mul, lt_div_iff₀ hp, shift_sq]
  nlinarith [show 0 ≤ radius x from Real.sqrt_nonneg _]

theorem shift_inverse_sq {x : Point 2} (hx : x ≠ 0) :
    radius (inversion x + axisTime) ^ 2 = radius (x + axisTime) ^ 2 / radius x ^ 2 := by
  have hp := (radius_pos hx).ne'
  rw [shift_sq, shift_sq, inv_radius hx]
  change (radius x)⁻¹ ^ 2 + 2 * ((radius x ^ 2)⁻¹ * x 0) + 1 = _
  field_simp
  ring

theorem shift_inverse_radius {x : Point 2} (hx : x ≠ 0) :
    radius (inversion x + axisTime) = radius (x + axisTime) / radius x := by
  apply (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _)
    (div_nonneg (show 0 ≤ radius _ from Real.sqrt_nonneg _) (radius_pos hx).le)).mp
  rw [div_pow, shift_inverse_sq hx]

/-- Spherical inversion becomes reflection in the Euclidean time-zero plane. -/
theorem chart_mirror {x : Point 2} (hx : x ≠ 0) (hu : radius x < 1) :
    chart (inversion x) =
      (QFTInfra.CFT.reflection (axis (0 : Axis 2))).mulVec (chart x) := by
  have hp := (radius_pos hx).ne'
  have hq := (radius_pos (shift_ne hu.ne)).ne'
  have ht (v : Point 2) : axisTime ⬝ᵥ v = v 0 := by
    simp [axisTime, axis, Pi.single_apply, dotProduct]
  change chart (inversion x) = (reflection axisTime).mulVec (chart x)
  rw [reflection_apply, radius_axisTime, ht, chart, chart, inversion, shift_inverse_sq hx]
  funext i
  simp only [inversion, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, axisTime_zero, smul_eq_mul]
  field_simp
  rw [shift_sq]
  ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
