module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Layout

/-! Evaluate the common physical table on the full tuple. A test in any one slot is a bounded measurable table on that slot. -/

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
    {a m j k N₀ : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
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

def operation (η : Wide) (hl : Location m j u r L M)
    (v : Stack.Tape) (e : Fin L.card ≃ ↥L) :
    ContinuousMultilinearMap ℝ (fun k => Space F u r (e k).val.2) ℝ :=
  ((N.eval _).flip (Stack.project g η M v)).compContinuousMultilinearMap
    ((layout g hl e).product η g.protect g.small)

def read (η : Wide) (hl : Location m j u r L M) (v : Stack.Tape) (x : View F u r) :=
  operation g η hl v L.equivFin.symm (fun k => x (L.equivFin.symm k).val)

theorem measured (η : Wide) (hl : Location m j u r L M) (v : Stack.Tape) :
    Indexed L (read g η hl v) := by
  refine indexed L.equivFin.symm (operation g η hl v L.equivFin.symm) ?_
  intro x i
  have ht : Tested ((N.eval _).flip (Stack.project g η M v)) := ⟨_,fun _ => rfl⟩
  exact Turn.tested_slot (layout g hl L.equivFin.symm) η g.protect g.small ht x i

theorem atomic (hl : Location m j u r L M) (hv : Stack.Matches F η v V)
    (p : Sample F u r) :
    read g η hl v (atoms η p) = V (graph g hl p).val := by
  let y := fun i => p (L.equivFin.symm i).val
  change N.eval _ ((layout g hl L.equivFin.symm).product η g.protect g.small
    (fun i => Support.point η (y i))) (Stack.project g η M v) = _
  rw [Support.Layout.product_point,Stack.project_point]
  exact hv _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
