module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Update

/-! Dilate all the subcells about the same center. This retains
the arrangement of the private inputs and the period lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

def dilate (L : Layout F u v n) : Layout F u (r*v) n where
  center i := r • L.center i
  scale i := ⟨r * (L.scale i).val,mul_pos (scale F ℓ).property (L.scale i).property⟩
  small i := (mul_le_of_le_one_right (scale F ℓ).property.le (L.small i)).trans
    (scale_le_one F ℓ)
  period i := by
    obtain ⟨p,hp⟩ := L.period i
    refine ⟨-((F.long*ℓ:ℕ):ℤ)+p,?_⟩
    change r * (L.scale i).val = _
    rw [zpow_add₀ F.period_pos.ne',← hp,← scale_lattice]
  inside i := by
    change ‖r • L.center i‖ + r*(L.scale i).val*u ≤ _
    rw [norm_smul_of_nonneg (scale F ℓ).property.le,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (L.inside i) (scale F ℓ).property.le
  apart i j h := by
    change r*(L.scale i).val*u + r*(L.scale j).val*u ≤ ‖r • L.center i - r • L.center j‖
    rw [← smul_sub,norm_smul_of_nonneg (scale F ℓ).property.le,mul_assoc,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (L.apart i j h) (scale F ℓ).property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
