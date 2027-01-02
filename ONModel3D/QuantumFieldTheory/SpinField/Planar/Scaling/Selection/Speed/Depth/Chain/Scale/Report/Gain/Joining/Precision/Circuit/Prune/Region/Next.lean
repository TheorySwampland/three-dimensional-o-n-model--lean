module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Region.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local

/-! The physical support invariant holds on the actual reduced branch, including an empty packet and an empty list of inherited slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Packet (packets mem_packets)
open Register (Packet)
open Cluster (site)
open Board (available RoomFor)
open Circuit.Action (Port)
open scoped Classical

variable {κ ι σ : Type} {F : Frame κ} {u r H δ v w b : ℝ} {m n : ℕ}
    {B X Y Z : Finset Site} {E : Finset (Finset Site)}
    (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ)
    {D : ι → Route} {U : σ → Route}

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 900000

include l in
theorem Region.next (hB : B ⊆ X) (hd : E ∈ packets H (available H X B))
    (hx : Rebase.Inside m r δ X Y) (h : Region g D B) :
    Region g (batch D (mem_packets.mp hd).2 (Board.vacant X B E)) Y :=
  Region.move g hx (Region.grow g l hB hd h)

open Turn.Draw (Marked)
open Transmit (Scope target)
open Regroup (options)
open Letter.Period.Magnetic.Packing (Grid)
variable {A M I : Finset Site} {p : Marked}
    (s : Scope m X A B Z M) (hp : p.1 ∈ packets H (available H X B))
    (e : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

include s hI l in
theorem Region.retained (J : Finset (Grid m)) (h : Region g D B) :
    Region g (batch D (Arrival.active (mem_packets.mp hp).2 e)
      (Board.vacant (place J Z I p e) B e.val)) (target m M p) :=
  Region.next g l (old s e J I) (packet hp e J I Z) (fits s hp e hI g J) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
