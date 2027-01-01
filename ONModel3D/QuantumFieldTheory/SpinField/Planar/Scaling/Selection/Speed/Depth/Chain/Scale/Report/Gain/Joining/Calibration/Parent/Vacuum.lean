module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Cut

/-! At the vacuum all ordinary children have empty node sets.
A single occupier can be compressed at its own center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Function Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (tile vacuum)
open Slot (Local Mass point)
open Support (Fiber)
open Cluster (Scheme)
open Lag (Collar)
open Mark.Tree (nodes)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {n m k : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (i : Grid m) (c : Collar F u r (r*δ/10) n)
    (hc : (width m:ℝ) = F.ratio.val^(n+k))

include hc in
theorem cut_position (x : Item) :
    position F r z m x =
      Initial.Place.act ((c.cut i).z,Slot.scale F n)
        (Item.scale (Slot.scale F k) (Placement.shift (-(r • embed (address z i))) x)) := by
  have he : Slot.scale F n * Slot.scale F k = tile F m 0 := by
    apply Subtype.ext
    rw [spacing_mul,Slot.scale_val,Slot.scale_val,Report.tile_zero,hc,pow_add,mul_inv]
  have hz : (tile F m 0).val • (-(r • embed (address z i))) + (c.cut i).z =
      -(r • embed z) := by
    change _ + r • Report.center i = _
    rw [smul_neg,← child_center (F := F),neg_add_cancel_left]
  rw [position,Initial.Place.act,Initial.Place.act,Mark.scale_item,he,scale_shift,shift_shift,hz]

include hc in
theorem vacant_nodes (S : Finset (Grid m)) (w : Fiber F (r*(1/2+δ)) r {address z i}) :
    nodes (Bundle.recenter z (material g l z S i w (fun _ => Initial.Place.blank F u))).val =
    nodes (Placement.place (c.cut i).z (Slot.scale F n)
      (Slot.shrinkBy (Slot.scale F k) (Bundle.recenter (address z i) w).val)) := by
  rw [material_nodes,Initial.Place.nodes ((c.cut i).z,Slot.scale F n),Mark.Tree.nodes_scale]
  have he : (nodes (idleAtom g l z S i (fun _ => Initial.Place.blank F u)).val).image
      (position F r z m) = ∅ := by
    ext j
    simp only [idle_nodes,notMem_empty,iff_false]
    rintro ⟨d,_,hd⟩
    obtain ⟨x,hx,_⟩ := mem_image.mp hd
    obtain ⟨a,ha,_⟩ := mem_image.mp hx
    obtain ⟨j,_⟩ := Mark.Tree.mem_nodes.mp ha
    exact Fin.elim0 j
  rw [he,union_empty]
  change _ = ((nodes (Placement.translate (-(r • embed (address z i))) w.val)).image _).image _
  simp only [nodes,Placement.translate,image_image]
  exact congrArg (univ.image ·) (funext fun j => cut_position z i c hc (w.val.2 j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
