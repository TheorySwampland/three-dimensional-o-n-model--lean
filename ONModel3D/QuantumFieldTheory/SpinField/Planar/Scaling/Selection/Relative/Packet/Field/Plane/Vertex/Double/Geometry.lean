module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Record
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Kelvin inversion sends bounded sets that have a positive margin
from the plane to bounded sets with a quantified margin. The same
radius determines the height and the cubic covariance factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)

theorem inversion_normal (x : Point 2) :
    (inversion x) 0 = x 0 / radius x^2 := by
  change (radius x^2)⁻¹ * x 0 = _
  rw [div_eq_mul_inv,mul_comm]

theorem inversion_norm {x : Point 2} (hx : x ≠ 0) :
    radius (inversion x) = (radius x)⁻¹ := by
  have hr := Geometry.radius_pos hx
  unfold inversion
  rw [Geometry.radius_smul (inv_nonneg.mpr (sq_nonneg _))]
  field_simp [hr.ne']

theorem normal_le_radius (x : Point 2) : |x 0| ≤ radius x := by
  have h := (norm_le_pi_norm x 0).trans (Collision.norm_le_radius x)
  simpa only [Real.norm_eq_abs,Geometry.interaction_radius] using h

theorem inversion_margin {x : Point 2} {a R : ℝ} (ha : 0 < a)
    (hx : a ≤ |x 0|) (hR : radius x ≤ R) :
    a/R^2 ≤ |(inversion x) 0| ∧ radius (inversion x) ≤ a⁻¹ := by
  have hax := hx.trans (normal_le_radius x)
  have hr := ha.trans_le hax
  have hx₀ : x ≠ 0 := by
    intro hz
    simp [hz] at hx
    exact ha.not_ge hx
  constructor
  · rw [inversion_normal,abs_div,abs_of_nonneg (sq_nonneg (radius x))]
    exact div_le_div_of_nonneg_right hx (sq_nonneg _) |>.trans' (div_le_div_of_nonneg_left ha.le
      (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hR 2))
  · rw [inversion_norm hx₀]
    exact inv_anti₀ ha hax

theorem inversion_height_factor {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (η : ℝ) :
    (d^6)⁻¹ * (t/d^2)^(-1+η) = t^(-1+η) * (d^2)^(-2-η) := by
  have hx : 0 < d^2 := sq_pos_of_pos hd
  have hc : (d^6)⁻¹ = (d^2)^(-(3:ℝ)) := by
    rw [Real.rpow_neg hx.le,show (3:ℝ) = (↑(3:ℕ):ℝ) from rfl,Real.rpow_natCast]
    congr 1
    ring
  rw [hc,Real.div_rpow ht.le hx.le,div_eq_mul_inv,
    ← Real.rpow_neg hx.le, ← mul_assoc, mul_comm ((d^2)^(-(3:ℝ))) (t^(-1+η)),
    mul_assoc,← Real.rpow_add hx]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
