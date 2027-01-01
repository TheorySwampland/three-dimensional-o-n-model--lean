module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Idle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Squeeze

/-! Every literal packet response follows the same affine change of the underlying sites. -/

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

open Support (Space Fiber)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Cluster (Scheme)
open Precision.Raise (active idle)

variable {κ A : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {X Y X' Y' B B' : Finset Site} {D E : Finset (Finset Site)}
    {η : Wide} {g : Group3} {z : Site} {β : Group3 →* Equiv.Perm A}
    (s : Scheme F u r H δ m n)
local notation "v" => r*(1/2+δ)
open Precision.Raise (Covered)

theorem raw (p : Packet H D) (q : Packet H E)
    (ht : 1/2+δ+u ≤ 1) (hd : Disjoint (Register.support D) B) (he : Disjoint (Register.support E) B')
    (hr : r ≤ 1) (hp : ∃ k : ℤ, r = F.period^k)
    (hy : Precision.Circuit.Fits m u r δ Y D) (hy' : Precision.Circuit.Fits m u r δ Y' E)
    (hb : Covered m Y B) (hb' : Covered m Y' B')
    (a : A) (hD : Turn.Draw.carry (fine m g z) D = E) (hB : B.image (fine m g z) = B')
    (d : Entries A F (r*(1/2+δ)) r) (hu : Uniform β η d)
    (U : A → Slot.Mass F u) (hv : Symmetry.Spatial.Strong β η U) (x : Record A p B) :
    Twin η g (r • embed z) (Precision.Circuit.raw s η p ht hd hr hp hy hb d U x)
      (Precision.Circuit.raw s η q ht he hr hp hy' hb' d U (transfer p q hd he a (β g) hD hB x)) :=
  squeeze s hy hy' hb hb' (glue s ht hd he
    (occupied s p q hd he a hD hB x d hu)
    (ordinary s p q hd he a hD hB x hr hp U hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
