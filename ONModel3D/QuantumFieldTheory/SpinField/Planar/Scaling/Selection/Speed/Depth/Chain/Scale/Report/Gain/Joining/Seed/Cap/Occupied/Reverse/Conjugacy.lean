module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Distance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quantized cap map conjugates inversion of the original cap to inversion of radius two. The identity also determines exactly when the target coordinate vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open QFTInfra.Foundation (Point)
open Stress.Geometry (radius_pos)
open UniqueCFT.Kelvin (inv)

variable {x a : Point 2} {r : ℝ}

theorem clear (ha : x ≠ a) (r : ℝ) :
    QFTInfra.Foundation.radius (x-a)^2 • offset r a x =
      (r^2-QFTInfra.Foundation.radius a^2) • (x-a) - QFTInfra.Foundation.radius (x-a)^2 • a := by
  have hp := radius_pos (sub_ne_zero.mpr ha)
  rw [offset_eq,smul_sub,smul_smul,mul_div_cancel₀ _ (by positivity)]

theorem balanced (hx : x ≠ 0) (ha : x ≠ a) (hb : turn r x ≠ a) :
    (QFTInfra.Foundation.radius x^2*QFTInfra.Foundation.radius (turn r x-a)^2) • offset r a (turn r x) =
      (r^2*QFTInfra.Foundation.radius (x-a)^2) • offset r a x := by
  rw [mul_smul,mul_smul,clear hb,clear ha]
  funext i
  have hp := radius_pos hx
  have he : QFTInfra.Foundation.radius x^2 * turn r x i = r^2*x i := by
    rw [turn_eq,Pi.smul_apply,smul_eq_mul]
    field_simp
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination (r^2-QFTInfra.Foundation.radius a^2) * he - a i * identity hx r a

theorem offset_inverse (hx : x ≠ 0) (ha : x ≠ a) (hb : turn r x ≠ a) :
    offset r a (turn r x) =
      (r^2*QFTInfra.Foundation.radius (x-a)^2 / (QFTInfra.Foundation.radius x^2*QFTInfra.Foundation.radius (turn r x-a)^2)) • offset r a x := by
  have hp := radius_pos hx
  have hy := radius_pos (sub_ne_zero.mpr hb)
  have he := balanced hx ha hb
  rw [div_eq_inv_mul,mul_smul,← he,inv_smul_smul₀ (by positivity)]

theorem image_square (hr : 0 < r) (hx : x ≠ 0) (ha : x ≠ a) :
    QFTInfra.Foundation.radius (image r a x)^2 = (2/r)^2 *
      (QFTInfra.Foundation.radius x^2 * QFTInfra.Foundation.radius (turn r x-a)^2 / QFTInfra.Foundation.radius (x-a)^2) := by
  rw [image,Stress.Geometry.radius_smul (by positivity),mul_pow,offset_square hx ha]

theorem nonzero (hr : 0 < r) (hx : x ≠ 0) (ha : x ≠ a) (hb : turn r x ≠ a) :
    image r a x ≠ 0 := by
  have hp := radius_pos hx
  have hd := radius_pos (sub_ne_zero.mpr ha)
  have hy := radius_pos (sub_ne_zero.mpr hb)
  have he : 0 < QFTInfra.Foundation.radius (image r a x)^2 := by rw [image_square hr hx ha]; positivity
  intro h
  simp [h,QFTInfra.Foundation.radius] at he

theorem conjugate (hr : 0 < r) (hx : x ≠ 0) (ha : x ≠ a) (hb : turn r x ≠ a) :
    image r a (turn r x) = (4:ℝ) • inv (image r a x) := by
  have hp := radius_pos hx
  have hd := radius_pos (sub_ne_zero.mpr ha)
  have hy := radius_pos (sub_ne_zero.mpr hb)
  change (2/r) • offset r a (turn r x) =
    (4:ℝ) • ((QFTInfra.Foundation.radius (image r a x)^2)⁻¹ • ((2/r) • offset r a x))
  rw [image_square hr hx ha,offset_inverse hx ha hb,smul_smul,smul_smul,smul_smul]
  exact congrArg (fun t : ℝ => t • offset r a x) (by field_simp; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
