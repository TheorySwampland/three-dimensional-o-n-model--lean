module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Measure

/-! Changing the reference level contracts all slots by the same lattice power and leaves the physical reading unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (act_compose)

theorem shifted {k : ℕ} (hi : i.1 ≤ j+1) (b : Item) :
    act (frame m (j+k) i) b = act (0,step m k) (act (frame m j i) b) := by
  rw [act_compose]
  refine congrArg (fun f => act f b) ?_
  refine Prod.ext (by simp [frame,Scaling.Selection.Letter.Period.Magnetic.Initial.Place.compose])
    (Subtype.ext ?_)
  change ((width m:ℝ)⁻¹)^(j+k-(i.1-1)) =
    ((width m:ℝ)⁻¹)^k * ((width m:ℝ)⁻¹)^(j-(i.1-1))
  rw [show j+k-(i.1-1) = k+(j-(i.1-1)) by omega,pow_add]

theorem shift_nodes (hl : Location m j u r L M) (p : Sample F u r) (k : ℕ) :
    (siteSet m j L p).image (act (0,step m k)) = siteSet m (j+k) L p := by
  rw [siteSet,siteSet,biUnion_image]
  refine biUnion_congr rfl fun i hi => ?_
  rw [image_image]
  exact congrArg (fun f => (nodes (p i).val).image f)
    (funext fun b => (shifted (hl.level i hi) b).symm)

variable (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
include hv hV

theorem rescale (hl : Location m j u r L M) (hb : Location m N u r L B)
    (hj : j ≤ N) :
    read g η hl v = read g η hb v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  refine Indexed.ext η (measured g η _ v) (measured g η _ v) fun p => ?_
  rw [atomic g _ hv,atomic g _ hv]
  refine hV (0,step m k) _ _ (graph_valid g hl p) (graph_valid g hb p) ?_
  rw [graph_nodes,graph_nodes,shift_nodes hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
