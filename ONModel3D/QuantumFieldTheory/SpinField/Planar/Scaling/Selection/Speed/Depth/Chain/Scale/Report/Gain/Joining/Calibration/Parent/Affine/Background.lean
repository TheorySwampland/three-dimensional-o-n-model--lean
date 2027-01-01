module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Term

/-! Register the full unmarked input with its translated and rotated singleton data. -/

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
open Support (Space)
open Turn (Corresponds)
variable {κ : Type} {F : Frame κ} {u r δ q : ℝ} {η : Wide} {n : ℕ}
    {x : Bundle.Pair F u r} (s : Cluster.Scheme F u r H δ m n)
    {w : Mark D}

structure Background (η : Wide) (q : ℝ) (x : Bundle.Pair F u r) : Prop where
  homogeneous : x.1 ∈ Bundle.homogeneous F u r (q^2)
  flat : x.2 ∈ Bundle.flat Site (Slot.Mass F u)
  symmetric : ∀ g, Corresponds η g q x x

theorem background (hx : x.1 ∈ Turn.activities F u r (q^2) η)
    (hy : x.2 ∈ Turn.singles F u η) : Background η q x :=
  ⟨hx.1,hy.1,Turn.corresponding hx.2 hy.2 hy.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
