module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Chart

/-! The compressed diagram has exactly the affine images of all the uncompressed nodes. This includes the old marked input. -/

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

open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (compose)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (act_compose)

namespace Anchor

variable {q : Sphere} {s : Spacing} {w d : ℝ} {o : Site}

variable (hl : Location m j u r L M) (hq : Room F m j u r L q w)

theorem composed (m j : ℕ) (q : Sphere) (i : SlotIndex) (b : Item) :
    act (q.1,q.2 * (frame m j i).2) b = act q (act (frame m j i) b) := by
  rw [act_compose]
  simp only [compose,frame,smul_zero,add_zero]

theorem graph_nodes (p : Sample F u r) :
    nodes (graph g hl hq p).val = (siteSet m j L p).image (act q) := by
  ext b
  rw [graph,Turn.assembled,siteSet,biUnion_image,mem_biUnion]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact ⟨_,(L.equivFin.symm k).property,mem_image.mpr
      ⟨_,mem_image_of_mem _ hx,(composed m j q _ x).symm⟩⟩
  rintro ⟨i,hi,hb⟩
  obtain ⟨k,hk⟩ := L.equivFin.symm.surjective ⟨i,hi⟩
  refine ⟨k,?_⟩
  change b ∈ (nodes (p (L.equivFin.symm k).val).val).image
    (act (q.1,q.2 * (frame m j (L.equivFin.symm k).val).2))
  rw [hk]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨y,hy,composed m j q i y⟩

theorem literal (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    (p : Sample F u r) :
    V (Native.graph g hl p).val = V (graph g hl hq p).val := by
  have hc := (graph g hl hq p).property
  refine hV q _ _ (graph_valid g hl p) ⟨hc.1,hc.2.1⟩ ?_
  rw [Native.graph_nodes,graph_nodes]

end Anchor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
