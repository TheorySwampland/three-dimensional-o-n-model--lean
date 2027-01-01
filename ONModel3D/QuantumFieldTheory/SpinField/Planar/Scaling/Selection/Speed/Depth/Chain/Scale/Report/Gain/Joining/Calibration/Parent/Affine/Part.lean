module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Group

/-! Transport the actual unmarked summand, including its output support. -/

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

theorem grouped (g : Group3) (z : Site) (h : Packet H D) (v : Mark D)
    (hx : Background η q x) (hp : Packet H (Turn.Draw.carry (fine m g z) D)) :
    Twin η g (r • embed z) (Turn.Draw.group s η h v q (fun _ => x))
      (Turn.Draw.group s η hp (transport (fine m g z) v) q (fun _ => x)) :=
  shifted s g z h v hx (relabel (fine m g z) ⟨D,v⟩) (marked_slide m g z v).symm hp

theorem part (hx : Background η q x) (hw : Turn.Draw.Cluster m H w)
    (hw' : Turn.Draw.Cluster m H (transport (fine m g z) w))
    (h : output m w = X) (h' : output m (transport (fine m g z) w) = Y) :
    Twin η g (r • embed z) (Precision.Circuit.part s η q x hw h) (Precision.Circuit.part s η q x hw' h') := by
  subst X Y
  exact grouped s g z hw.1 w hx hw'.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
