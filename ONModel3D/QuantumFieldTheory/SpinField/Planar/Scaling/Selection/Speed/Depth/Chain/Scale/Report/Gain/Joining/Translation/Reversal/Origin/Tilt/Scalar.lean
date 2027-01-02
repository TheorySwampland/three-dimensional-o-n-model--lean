module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Product

/-! The scalar version retains the full ambient domain on the second side of each mixed difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset
open scoped Classical

theorem leibniz (f g : Finset Site → ℝ) (E X : Finset Site) :
    difference (fun U => f U * g U) E X =
      ∑ Y ∈ X.powerset, difference f E Y * difference g (E ∪ Y) (X \ Y) := by
  simpa only [variation_real] using
    difference_pair (· * ·) (fun _ _ _ => sub_mul ..) (fun _ _ _ => mul_sub ..) f g E X

theorem complement_join {V X Y : Finset Site} (hx : X ⊆ V) (hy : Y ⊆ X) :
    V \ X ∪ Y = V \ (X \ Y) := by
  ext i
  simp only [mem_union,mem_sdiff]
  by_cases hi : i ∈ Y
  · simp [hi,hx (hy hi)]
  simp [hi]

theorem leibniz_at (f g : Finset Site → ℝ) {V X : Finset Site} (hx : X ⊆ V) :
    difference (fun U => f U * g U) (V \ X) X =
      ∑ Y ∈ X.powerset, difference f (V \ X) Y * difference g (V \ (X \ Y)) (X \ Y) := by
  rw [leibniz]
  exact sum_congr rfl fun _ h => by rw [complement_join hx (mem_powerset.mp h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
