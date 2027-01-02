module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Match

/-! The first packet and the initial graph can be glued directly on their original chart. The test on a signed packet is multilinear and agrees with that chart on atoms. -/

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

open Precision.Circuit.Board (RoomFor)
open Translation.Reversal
open Acceleration.Cluster (site)

variable (ht : T ∈ packets H (outside H B M₀))

include g ht in
theorem room :
    RoomFor r u u u M₀ (Register.support T) (M₀ ∪ Register.support T) := by
  refine ⟨subset_union_left,subset_union_right,le_rfl,le_rfl,?_⟩
  intro x hx y hy
  obtain ⟨Y,hY,he⟩ := Register.mem_support.mp hy
  have ha := (mem_filter.mp ((mem_packets.mp ht).1 hY)).2
  rw [norm_sub_rev]
  exact gap g ((Register.apart_iff g.geometry.positive.le).mp ha y he x hx)

def entry (η : Wide) (v : Stack.Tape) (z : Space F u r M₀) (y : Row F u r) : ℝ :=
  N.eval _ ((room g ht).glue η z (Stack.product g η (mem_packets.mp ht).2 y))
    (Stack.project g η (M₀ ∪ Register.support T) v)

theorem entry_test (η : Wide) (v : Stack.Tape) (z : Space F u r M₀) :
    Realized T (entry g ht η v z) := by
  let L := (N.eval _).flip (Stack.project g η (M₀ ∪ Register.support T) v)
  have hL : Tested L := ⟨_,fun _ => rfl⟩
  have hT := (mem_packets.mp ht).2
  refine ⟨hT.enumerate,(Origin.right (room g ht) η L z).compContinuousMultilinearMap
    ((Stack.layout g hT).product η g.protect g.small),?_,fun _ => rfl⟩
  intro x i
  exact Turn.tested_slot (Stack.layout g hT) η g.protect g.small
    (Origin.tested_right (room g ht) η hL z) x i

theorem entry_points (hv : Stack.Matches F η v V)
    (b : Fiber F u r M₀) (w : Samples F u r) :
    ∃ c : Fiber F u r (M₀ ∪ Register.support T),
      entry g ht η v (Support.point η b) (points η w) = V c.val ∧
      nodes c.val = nodes b.val ∪ nodes (Stack.combined (mem_packets.mp ht).2 w) := by
  have hT := (mem_packets.mp ht).2
  let x := fun i => w (site hT i)
  let y := (Stack.layout g hT).assemble x
  let c := (room g ht).joined (b,y)
  refine ⟨c,?_,?_⟩
  · change N.eval _ ((room g ht).glue η (Support.point η b)
      ((Stack.layout g hT).product η g.protect g.small (fun i => Support.point η (x i))))
        (Stack.project g η (M₀ ∪ Register.support T) v) = _
    rw [Support.Layout.product_point,(room g ht).point,Stack.project_point]
    exact hv _
  change nodes (Flow.join b.val ((Stack.layout g hT).assemble x).val) = _
  rw [Network.Flow.Mark.Tree.nodes_join,Stack.assemble]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
