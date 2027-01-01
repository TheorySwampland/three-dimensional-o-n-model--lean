module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Scatter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Restore

/-! Reinsert the measured unmarked packet in the transported letter sum. -/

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
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r δ t : ℝ} {n : ℕ}
    {η : Wide} {β : Group3 →* Equiv.Perm A}
    (s : Cluster.Scheme F u r H δ m n)
    (a : A) {P L : Site → Word A m → Law A}
    (hp : Natural β t P) (hl : Natural β t L)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hf : ∃ k : ℤ, r = F.period^k)
    {d : Entries A F (r*(1/2+δ)) r} {U : A → Slot.Mass F u}
    (hu : Uniform β η d) (hv : Symmetry.Spatial.Strong β η U)
    {w : Mark D} (hw : Turn.Draw.Cluster m H w)
    (hw' : Turn.Draw.Cluster m H (transport (fine m g z) w))
    (h : X.image (travel g z) = Y)

include hp hl hu hv h

theorem joined {q : ℝ} {x : Bundle.Pair F u r} (hx : Background η q x)
    {p : Law A} (hs : ∀ k a, p.mass (β k a) = p.mass a) :
    Duo η β g z
      (Precision.Circuit.joined s η (zone m t) a P L ht hr hf d U hw X q x (array p _))
      (Precision.Circuit.joined s η (zone m t) a P L ht hr hf d U hw' Y q x (array p _)) :=
  (scatter s a hp hl ht hr hf hu hv hw hw' h).restore hs
    (Turn.Draw.output_image (project m g z) w).symm (part s hx hw hw' rfl rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
