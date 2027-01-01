module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Slide

/-! Recenter a transported fiber before testing its signed local measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Turn (polarity_assemble tested_slot assembled)
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

open QFTInfra.Foundation (Point)
variable {a b : Point 2}
open Letter.Period.Magnetic.Placement (translate translate_price)
open Turn (tested_reindex Paired Same)

def travel (g : Group3) (z : Site) : Equiv.Perm Site := (site g.1).trans (Equiv.addLeft z)

theorem travel_apply (g : Group3) (z i : Site) : travel g z i = z + site g.1 i := rfl

theorem translated (b : Point 2) (w : Family) :
    nodes (translate b w) = (nodes w).image (Letter.Period.Magnetic.Placement.shift b) := by
  rw [nodes,nodes,image_image]
  rfl

theorem home_nodes (g : Group3) (z i : Site) (x : Fiber F u r {i})
    (y : Fiber F u r {travel g z i})
    (h : (nodes x.val).image (image g (r • embed z)) = nodes y.val) :
    (nodes (Bundle.recenter i x).val).image (Cube.item g) =
      nodes (Bundle.recenter (travel g z i) y).val := by
  change (nodes (translate (-(r • embed i)) x.val)).image _ =
    nodes (translate (-(r • embed (travel g z i))) y.val)
  rw [translated,translated,← h,image_image,image_image]
  refine congrArg (fun f => (nodes x.val).image f) (funext fun v => ?_)
  have hi (w : Point 2) :
      point_linear g.1 (w + -(r • embed i)) =
        point_linear g.1 w + r • embed z + -(r • embed (travel g z i)) := by
    rw [map_add,map_neg,map_smul,travel_apply,map_add,smul_add,
      embed_site,point_linear_apply g.1 (embed i)]
    abel
  rcases v with ⟨w,d,j⟩|⟨w,d,j⟩
  · exact congrArg Sum.inl (Prod.ext (hi w) rfl)
  exact congrArg Sum.inr (Prod.ext (hi w) rfl)

theorem home {z i : Site} {x : Space F u r {i}} {y : Space F u r {travel g z i}}
    (h : Twin η g (r • embed z) x y) :
    Same η (Cube.push g (Bundle.home i x)) (Bundle.home (travel g z i) y) := by
  intro L ht hl
  refine h ((L.comp (Cube.push g)).comp (Bundle.home i))
    (L.comp (Bundle.home (travel g z i))) (tested_reindex _ _ (Cube.tested_push g ht))
    (tested_reindex _ _ ht) ?_
  intro a b he
  simp only [ContinuousLinearMap.comp_apply,Bundle.home_point,Cube.push_point,map_smul,smul_eq_mul]
  have hp : polarity g.2 (Bundle.recenter i a).val = polarity g.2 a.val := by
    change polarity g.2 (translate (-(r • embed i)) a.val) = _
    simpa only [neg_smul] using Turn.polarity_translate g i a.val (-r)
  rw [hp]
  apply congrArg (_ * ·)
  apply hl
  rw [Cube.turn,Cube.nodes]
  exact home_nodes g z i a b he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
