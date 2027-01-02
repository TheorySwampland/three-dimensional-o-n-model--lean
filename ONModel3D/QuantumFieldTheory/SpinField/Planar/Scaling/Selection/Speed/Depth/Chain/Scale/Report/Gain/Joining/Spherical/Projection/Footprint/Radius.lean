module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Valid
import Mathlib.Tactic.Linarith

/-! Keep the actual scale of a narrowed graph in its radial estimate.
This gives disjoint microscopic caps before the first pressure step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Footprint.Narrow

open Network Network.Flow
open QFTInfra.Foundation (radius)
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s : ℝ}
    {a : Spacing} {v : Atlas.Space}
    (h : Narrow M F' s a) (z : Anchor v) (w : Slot.Local F' u)

include h

theorem at_scale (hu : u < 1/2) (i : Fin w.val.1) :
    QFTInfra.Foundation.radius (Micro.narrow s a (w.val.2 i)).center +
      5*(M.guard*(Micro.narrow s a (w.val.2 i)).last F.ratio.val) < s := by
  have hs := a.property.trans_le h.small
  rw [Micro.narrow_center,Stress.Geometry.radius_smul hs.le]
  have hp := Current.Multiple.radius_le_norm (w.val.2 i).center
  have he : QFTInfra.Foundation.radius (w.val.2 i).center + F'.protect*(w.val.2 i).last F'.ratio.val < 1 := by
    linarith only [hp,w.property.2.2 i,hu,mul_nonneg h.protect ((w.val.2 i).last_pos F'.ratio_ge).le]
  refine lt_of_le_of_lt (add_le_add le_rfl (h.extent _)) ?_
  rw [← mul_add]
  exact mul_lt_of_lt_one_right hs he

theorem reach_at (hu : u < 1/2) (ρ : Spacing) (i : Fin w.val.1) :
    let g := realize z ρ (Micro.shrink s a w.val)
    dist (g.point i) v + M.guard*g.finalScale F.ratio.val i ≤ ρ.val*s := by
  let g := Micro.shrink s a w.val
  change dist (Atlas.chart z.pole ((realize z ρ g).word.2 i).center) v + _ ≤ _
  erw [cell z ρ g i]
  refine (add_le_add (Patch.close z ρ (g.2 i).center) (guard M z ρ g i)).trans ?_
  have hp := mul_pos (zero_lt_one.trans_le M.guard_pos)
    ((g.2 i).last_pos F.ratio_ge)
  have he : QFTInfra.Foundation.radius (g.2 i).center + 5*(M.guard*(g.2 i).last F.ratio.val) < s :=
    h.at_scale w hu i
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,hp]) ρ.property.le

end Footprint.Narrow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
