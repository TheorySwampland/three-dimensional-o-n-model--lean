module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Clearance

/-! Delete the isolated input to obtain a genuine exterior chart. Its frozen part is identical for all replacements of that input. -/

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
    {a m j k N : ℕ} {L : Finset SlotIndex}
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

open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Clear remote restore)
open Scaling.Selection.Letter.Period.Magnetic.Placement (place)
open Acceleration.Register (Isolated)

variable (c : Choice m H S T)
    (h : Location m j u r (append L j T) B)
    (p : Sample F u r) (w : Samples F u r)
    {i : Site} (hu : 1/3 ≤ u) (hl : Location m j u r L M)
    (hT : T ∈ packets H (outside H Z M))
    (hi : ({i} : Finset Site) ∈ assemble c) (he : Isolated m H (assemble c) {i})

local notation "q₀" => Joint.frame F r a m i

include hu hl hi he

theorem clear {b : Item} (hb : b ∈ siteSet m j L p ∪ nodes (Joint.outside w (Fair.packet g.geometry (mem_packets.mp hT).2 c) i a m)) : Clear F q₀ b := by
  rcases mem_union.mp hb with hb|hb
  · exact frozen_clear g c hu hl hT hi p hb
  obtain ⟨X,hX,hx,hb⟩ := (Joint.outside_nodes w (Fair.packet g.geometry (mem_packets.mp hT).2 c) i _).mp hb
  exact Joint.cleared w hu he hX hx hb g (Fair.packet g.geometry (mem_packets.mp hT).2 c)

include h in
theorem exterior (hv : Stack.Matches F η v V) (hf : Fresh L (j+1)) :
    ∃ O : Flow.Family, Mark.Book.Remote F O ∧
      (nodes O).image (act q₀) = siteSet m j L p ∪ nodes (Joint.outside w (Fair.packet g.geometry (mem_packets.mp hT).2 c) i a m) := by
  obtain ⟨z,_,hz⟩ := branch_graph g c h p hv hf (mem_packets.mp hT).2
    (update w {i} (Support.unit F u r {i}))
  change nodes z.val = siteSet m j L p ∪ nodes (Joint.outside w (Fair.packet g.geometry (mem_packets.mp hT).2 c) i a m) at hz
  have hvalid : Valid F z.val := ⟨z.property.1,z.property.2.1⟩
  have hr := Scaling.Selection.Letter.Period.Magnetic.Initial.Place.remote (q := q₀) hvalid (Slot.scale_lattice F a) (fun k =>
    clear g c p w hu hl hT hi he (hz ▸ mem_nodes.mpr ⟨k,rfl⟩))
  exact ⟨_,hr,(Scaling.Selection.Letter.Period.Magnetic.Initial.Place.restore q₀ z.val).trans hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
