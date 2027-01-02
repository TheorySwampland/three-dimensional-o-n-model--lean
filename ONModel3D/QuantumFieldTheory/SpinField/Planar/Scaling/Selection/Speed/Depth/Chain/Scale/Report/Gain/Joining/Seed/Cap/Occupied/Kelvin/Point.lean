module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Unit

/-! The physical reflection multiplies the unit of each leg by the same factor as the conjugated test integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Finset Critical
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good)
open Letter.Period.Magnetic.Initial.Window (change_scale image)
open scoped Classical

variable {f : RealTest} {n : ℕ} {Δ : ℝ} (c : Point 2) (r : Spacing)

theorem dilation (x : Point 2) :
    Reverse.dilation c r.val (r.val • x + c) = (QFTInfra.Foundation.radius x ^ 2)⁻¹ := by
  rw [Reverse.dilation,add_sub_cancel_right,Stress.Geometry.radius_smul r.property.le,mul_pow,
    div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ r.property.ne'),one_mul]

theorem point (x : Point 2) :
    Reverse.reflected c r.val (r.val • x + c) = r.val • UniqueCFT.Kelvin.inv x + c := by
  rw [Reverse.reflected,Reverse.turn_eq]
  change Reverse.dilation c r.val (r.val • x + c) • (r.val • x + c - c) + c = _
  rw [dilation,add_sub_cancel_right,smul_comm]
  rfl

theorem primary (Δ : ℝ) (x : Point 2) :
    (Reverse.dilation c r.val (r.val • x + c))^Δ = QFTInfra.Foundation.radius x^(2 * -Δ) := by
  have hn : 0 ≤ QFTInfra.Foundation.radius x := (norm_nonneg _).trans (Collision.norm_le_radius x)
  rw [dilation,Real.inv_rpow (sq_nonneg _),← Real.rpow_neg (sq_nonneg _)]
  simpa only [Nat.cast_ofNat] using
    (Real.rpow_natCast_mul hn (2:ℕ) (-Δ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
