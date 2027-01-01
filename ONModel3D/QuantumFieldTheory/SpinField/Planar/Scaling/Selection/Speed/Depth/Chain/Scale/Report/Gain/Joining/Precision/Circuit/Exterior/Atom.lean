module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Geometry

/-! At a point input the apparent change of scale at an isolated child cancels its exact translation back to the old center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (Packet Isolated fine width_real position source zoom anchor)
open Turn
open Cluster (Scheme site)
open Initial.Window (shrink reduced)

variable {H δ q : ℝ} {a m k : ℕ} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (h : Room F u η γ)
    {w : Draw.Mark D} (hc : Draw.Cluster m H w)

local notation "v₀" => r*(1/2+δ)
open Report (tile vacuum)
variable (k : ℕ)

def moved (D : Finset (Finset Site)) (b : Fiber F (v₀) r X) :
    Fiber F u r (source m H D X) :=
  if hi : Isolated m H D X then
    atom (source_one hi) (reduced h k (Bundle.recenter (anchor X)
      (⟨b.val,b.property.enlarge g.room (anchored hi).subset⟩ : Fiber F u r {anchor X})))
  else ⟨b.val,b.property.enlarge g.room (source_many D hi).symm.subset⟩

theorem relocate_point (D : Finset (Finset Site)) (b : Fiber F (v₀) r X) :
    relocate g h k D X (Support.point η b) = Support.point η (moved g h k D b) := by
  rw [relocate,moved]
  by_cases hi : Isolated m H D X
  · simp only [dite_eq_left hi,ContinuousLinearMap.comp_apply,Start.includeCell_point,
      Bundle.home_point,Initial.Window.shrink_point,input_point]
  rw [dite_eq_right hi,dite_eq_right hi,Start.includeCell_point]

variable (hw : (width m:ℝ) = F.ratio.val^(a+k))
include hw

theorem restore_position (z : Site) (x : Item) :
    act (fine m r z,scale F a)
        (Item.scale (scale F k) (Placement.shift (-(r • embed z)) x)) =
      act (0,tile F m 0) x := by
  have he : scale F a * scale F k = tile F m 0 := by
    apply Subtype.ext
    rw [spacing_mul,Slot.scale_val,Slot.scale_val,Report.tile_zero,hw,pow_add,mul_inv]
  rw [act,act,Mark.scale_item,he,Parent.scale_shift,Parent.shift_shift,Report.tile_zero,
    smul_neg,fine,neg_add_cancel]

theorem moved_nodes (D : Finset (Finset Site)) (b : Fiber F (v₀) r X) :
    (nodes (moved g h k D b).val).image
        (act (Register.origin m H r D X,zoom F a m H D X)) =
      (nodes b.val).image (act (0,tile F m 0)) := by
  by_cases hi : Isolated m H D X
  · rw [moved,dite_eq_left hi,Register.origin,ite_eq_left hi,zoom,ite_eq_left hi]
    change (nodes (Slot.shrinkBy (scale F k)
      (Placement.translate (-(r • embed (anchor X))) b.val))).image _ = _
    rw [Mark.Tree.nodes_scale]
    simp only [nodes,Placement.translate,image_image]
    exact congrArg (univ.image ·) (funext fun j => restore_position (r := r) k hw _ (b.val.2 j))
  rw [moved,dite_eq_right hi,Register.origin,ite_eq_right hi,zoom,ite_eq_right hi]
  rw [show (⟨(width m:ℝ)⁻¹,inv_pos.mpr (width_real m)⟩ : Critical.Spacing) =
      tile F m 0 from Subtype.ext Report.tile_zero.symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
