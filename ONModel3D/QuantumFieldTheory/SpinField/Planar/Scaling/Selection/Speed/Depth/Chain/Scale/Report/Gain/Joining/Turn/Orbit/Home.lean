module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Recenter

/-! Recentering two rotated singleton graphs intertwines the action on their actual measures. This applies without any translation invariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Slot (Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Calibration.Symmetry
open Support (Space Fiber)
open Acceleration.Bundle (Activity Sheet)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r A : ℝ} {X Y : Finset Site}
    {η θ : Wide} {g : Group3}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Letter.Period.Magnetic.Placement (translate)
open Acceleration.Bundle (home recenter home_point)

theorem recenter_nodes {i : Site} {a : Fiber F u r {i}} {b : Fiber F u r {site g.1 i}}
    (he : (nodes a.val).image (Cube.item g) = nodes b.val) :
    (nodes (recenter i a).val).image (Cube.item g) = nodes (recenter (site g.1 i) b).val := by
  change (nodes (translate (-(r • embed i)) a.val)).image _ =
    nodes (translate (-(r • embed (site g.1 i))) b.val)
  rw [← neg_smul,← neg_smul,translated,translated,← he,Finset.image_image,Finset.image_image]
  refine congrArg (fun f => (nodes a.val).image f) (funext fun z => ?_)
  have hi (y : QFTInfra.Foundation.Point 2) :
      point_linear g.1 (y + (-r) • embed i) = point_linear g.1 y + (-r) • embed (site g.1 i) := by
    rw [map_add,map_smul,embed_site,point_linear_apply g.1 (embed i)]
  rcases z with ⟨y,d,j⟩|⟨y,d,j⟩
  · exact congrArg Sum.inl (Prod.ext (hi y) rfl)
  exact congrArg Sum.inr (Prod.ext (hi y) rfl)

theorem Paired.home {i : Site} {a : Space F u r {i}} {b : Space F u r {site g.1 i}}
    (h : Paired η g a b) :
    Same η (Cube.push g (Bundle.home i a)) (Bundle.home (site g.1 i) b) := by
  intro L ht hl
  refine h ((L.comp (Cube.push g)).comp (Bundle.home i))
    (L.comp (Bundle.home (site g.1 i)))
    (tested_reindex _ _ (Cube.tested_push g ht)) (tested_reindex _ _ ht) ?_
  intro z w he
  simp only [ContinuousLinearMap.comp_apply,home_point,Cube.push_point,map_smul,smul_eq_mul]
  have hp : polarity g.2 (recenter i z).val = polarity g.2 z.val := by
    change polarity g.2 (translate (-(r • embed i)) z.val) = _
    rw [← neg_smul,polarity_translate]
  rw [hp]
  refine congrArg (_ * ·) (hl _ _ ?_)
  rw [Cube.turn,Cube.nodes]
  exact recenter_nodes he

theorem Balanced.at_site {x : Activity F u r} (h : Balanced η A x)
    (g : Group3) (i : Site) :
    Same η (Cube.push g (x.1 i)) (x.1 (site g.1 i)) := by
  have hh := (h g {i} {site g.1 i} (Finset.image_singleton ..)).home
  simpa only [Bundle.view_one,Bundle.home_move,Support.toSlot_single] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
