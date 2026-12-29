module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Changing physical units preserves the lattice patch and changes
the two-spin weight only through its field multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)

theorem cell_zoom {s : ℝ} (hs : 0 < s) (a : Spacing) (u : Point 2) :
    Collision.cell (zoomMesh s hs a) u = Collision.cell a (s • u) := by
  funext j
  simp only [Collision.cell, zoomMesh, Dilation.mesh, Pi.smul_apply, smul_eq_mul]
  congr 1
  field_simp [hs.ne', a.property.ne']

theorem innerRadius_zoom {s : ℝ} (hs : 0 < s) (a : Spacing) :
    innerRadius (zoomMesh s hs a) 1 = innerRadius a s := by
  simp only [innerRadius, zoomMesh, Dilation.mesh]
  congr 1
  field_simp [hs.ne', a.property.ne']

theorem patch_zoom {s : ℝ} (hs : 0 < s) (a : Spacing) (u : Point 2) :
    patch (zoomMesh s hs a) 1 u = patch a s u := by
  simp only [patch, one_smul, cell_zoom hs, innerRadius_zoom hs]

theorem axisPoint_smul (s t : ℝ) : s • axisPoint t = axisPoint (s * t) := by
  rw [axisPoint, ← Pi.single_smul, smul_eq_mul]
  rfl

theorem weight_zoom {s g : ℝ} (hs : 0 < s) (hg : 0 < g)
    (b : Length.Band) (a z : Spacing) (W : SpinConfiguration 2 → ℝ) (t : ℝ) :
    weight b (zoomMesh s hs a) (zoomUnit z hg) W (t / s) =
      ((Real.sqrt g)⁻¹) ^ 2 * weight b a z W t := by
  have ht : s • axisPoint (t / s) = axisPoint t := by
    rw [axisPoint_smul, show s * (t / s) = t by field_simp]
  rw [weight, weight, cell_zoom hs, ht]
  simp only [zoomUnit, mul_pow, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
