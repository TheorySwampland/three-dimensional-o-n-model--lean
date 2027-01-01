module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Transition

/-! A visible packet and all children of an exterior packet form a single legal fine packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem branch (hv : v ∈ branches m H S M) : Acceleration.Register.Packet H v.1 :=
  (mem_packets.mp (mem_filter.mp hv).2).2

theorem allowed (ht : Acceleration.Register.Packet H T) :
    (blocks (lattice H)).Allowed T := by
  have h : T ∈ packets H T := mem_packets.mpr ⟨Subset.rfl,ht⟩
  rw [Packet.packets_eq ht.connected] at h
  exact ((blocks _).mem_families.mp h).2

theorem assembled (g : Geometry m H r u δ) (hv : Acceleration.Register.Packet H v.1)
    (ht : T ∈ packets H (distant (lattice H) P (M ∪ Draw.output m v.2)))
    (w : Draw.Choice m H S T) :
    Acceleration.Register.Packet H (v.1 ∪ Draw.assemble w) := by
  have ha := allowed (mem_packets.mp ht).2
  refine Draw.packet_union (m := m) (p := v) (q := Draw.combined (Draw.ensemble w)) g hv
    ((Draw.components w ha).packet g) ?_
  rw [Draw.partition_output w g ha]
  intro x hx y hy
  obtain ⟨Y,hY,hy⟩ := mem_support.mp hy
  exact ((mem_filter.mp ((mem_packets.mp ht).1 hY)).2.restrict Subset.rfl subset_union_right).flip
    x hx y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
