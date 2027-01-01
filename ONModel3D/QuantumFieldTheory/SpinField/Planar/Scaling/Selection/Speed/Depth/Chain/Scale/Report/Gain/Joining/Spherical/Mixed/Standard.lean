module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Aligned

/-! Identify the actual inner factor in each split with the
ordinary state of a genuine legal family. This reads all of the
descendants at once and uses just one change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

variable {g w F} {d : ℝ}
    (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*F.protect ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (hp : g.Protected d F.ratio.val)
local notation "underAt" => Diagram.BranchInside F.protect F.ratio.val (p)

include hc hg hd h hw hp

set_option maxHeartbeats 950000 in
theorem standard (j : Diagram.Chain (σ)) (ha : g.Aligned w F j) :
    g.sourceAt w b L D F j = b.state (induced L (g.patch w j) w) D F
      ((g.subgraph w F j).place (g.patch w j)) := by
  have hv := (copy hc hg hd h hw hp j).evaluates
    (v := lift J w (g.patch w j) ∘ g.branch w b L D F)
    (R := b.rule (induced L (g.patch w j) w) D F.ratio (token J))
    (one_lt_two.trans_le (Book.bound h)) h.ratio
    (fun i hi => step b L D hc hg hd h hw j ha i (Interior.mem.mp hi))
  have he := b.evaluates (induced L (g.patch w j) w) D h (sub_legal hc hg hd h hw hp j)
  rw [nodes] at he
  rw [sourceAt,input,map_prod]
  exact hv.unique he h.one F.ratio_ge

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
