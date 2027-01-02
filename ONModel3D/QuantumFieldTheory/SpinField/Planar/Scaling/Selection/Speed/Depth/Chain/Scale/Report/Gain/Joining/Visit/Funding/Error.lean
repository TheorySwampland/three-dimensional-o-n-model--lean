module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Bend

/-! A selected child center differs from its unrounded value by at most one fine mesh spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Network Network.Flow Filter Critical
open Network.Flow.Slot (scale)
open Acceleration.Menu (Size location bend rounded nearest_error)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r : ℝ} {j i m : ℕ}

theorem location_error (b : Size F r j i) (hm : 8 ≤ m) {x : Point 2}
    (hx : QFTInfra.Foundation.radius x < 1/2) :
    ‖(scale F j).val • x - location r (scale F j).val m x‖ ≤ r / width m := by
  let z := ((scale F j).val / r) • x
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have he : r • z = (scale F j).val • x := by
    rw [show z = ((scale F j).val / r) • x from rfl,smul_smul,mul_div_cancel₀ _ b.positive.ne']
  rw [b.location_eq hm hx,bend,← he,← smul_sub,norm_smul_of_nonneg b.positive.le,div_eq_mul_inv r (width m:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ b.positive.le
  change ‖z - (width m:ℝ)⁻¹ • embed (rounded m z)‖ ≤ (width m:ℝ)⁻¹
  calc
    _ = ‖(width m:ℝ)⁻¹ • ((width m:ℝ) • z - embed (rounded m z))‖ := by
      rw [smul_sub,inv_smul_smul₀ hw.ne']
    _ ≤ _ := by
      rw [norm_smul_of_nonneg (inv_pos.mpr hw).le]
      exact mul_le_of_le_one_right (inv_pos.mpr hw).le (nearest_error _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
