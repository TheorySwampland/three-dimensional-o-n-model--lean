module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Step

/-! The translation on a fine packet scales with one parent width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Turn.Draw (Mark Marked transport relabel output)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Lift (marker)

variable {X Y Z : Finset Site} {D E V : Finset (Finset Site)} {g : Group3}
    {m : ℕ} {H : ℝ} {z : Site}

theorem decompose (g : Group3) (z : Site) (X : Finset Site) :
    X.image (travel g z) = Register.shift z (X.image (site g.1)) := by
  rw [← Turn.Draw.image_shift,image_image]
  rfl

theorem connected (g : Group3) (z : Site) (X : Finset Site) :
    Precision.Count.Connected H (X.image (travel g z)) ↔ Precision.Count.Connected H X := by
  rw [decompose,Register.connected_shift,Turn.Draw.connected_iff g]

theorem project (m : ℕ) (g : Group3) (z x : Site) :
    Block.index 0 m (fine m g z x) = travel g z (Block.index 0 m x) := by
  change Block.index 0 m (width m • z + site g.1 x) = z + site g.1 _
  rw [Register.parent_shift,Turn.Draw.site_index g]

theorem packet (m : ℕ) (g : Group3) (z : Site) (D : Finset (Finset Site)) :
    Packet H (Turn.Draw.carry (fine m g z) D) ↔ Packet H D := by
  rw [show Turn.Draw.carry (fine m g z) D = Register.move m z (Turn.Draw.carry (site g.1) D) by
    rw [← Turn.Draw.carry_move]; unfold Turn.Draw.carry; rw [image_image]
    exact image_congr fun X _ => by simp only [Function.comp_apply,image_image]; rfl,
    Turn.Draw.packet_move,Turn.Draw.packet_iff g]

theorem cluster (m : ℕ) (g : Group3) (z : Site) (w : Mark D) :
    Turn.Draw.Cluster m H (transport (fine m g z) w) ↔ Turn.Draw.Cluster m H w := by
  rw [Turn.Draw.Cluster,Turn.Draw.Cluster,packet m g z D,Turn.Draw.output_image (project m g z),connected]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
