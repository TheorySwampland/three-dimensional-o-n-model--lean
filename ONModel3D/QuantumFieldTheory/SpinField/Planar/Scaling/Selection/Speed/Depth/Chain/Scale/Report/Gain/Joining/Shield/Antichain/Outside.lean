module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Pixel

/-! After the actual positive dilation, pixels disjoint from a set of ancestors remain outside every corresponding half-cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation (Point)
open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center index tile_dist index_mem)

variable {m n : ℕ} {z s : Site} {x : Point 2}

theorem pixel_outside {Y : Finset Site} {r : ℝ} (hr : 0 < r)
    (h : ‖(width m:ℝ)^n • x - embed z‖ < 1/2) (ha : ancestor m n z ∉ Y)
    (hs : s ∈ Y) : r/2 < ‖r • x - r • embed s‖ := by
  rw [← smul_sub,norm_smul_of_nonneg hr.le,div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left (pixel_far h fun he => ha (he.symm ▸ hs)) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
