module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Same

/-! Every slot has its own physical unit. The active input and the still frozen slots share a single placement on the terminal grid. -/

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

abbrev Sample (F : Frame κ) (u r : ℝ) := ∀ i : SlotIndex, Fiber F u r i.2

def layout (hl : Location m j u r L M) (e : Fin L.card ≃ ↥L) :
    Support.Layout F u u r r (fun k => (e k).val.2) M where
  center _ := 0
  scale k := (frame m j (e k).val).2
  small _ := small _ _ _
  period _ := periodic g _ _
  inside k x hx := by
    rw [add_zero]
    exact hl.inside _ (e k).property _ hx
  apart k l hn x hx y hy := by
    rw [add_zero,add_zero]
    have he : (e k).val ≠ (e l).val := fun hh => hn (e.injective (Subtype.ext hh))
    exact hl.apart _ (e k).property _ (e l).property he _ hx _ hy

def graph (hl : Location m j u r L M) (p : Sample F u r) : Fiber F u r M :=
  (layout g hl L.equivFin.symm).assemble (fun k => p (L.equivFin.symm k).val)

theorem graph_valid (hl : Location m j u r L M) (p : Sample F u r) :
    Valid F (graph g hl p).val :=
  ⟨(graph g hl p).property.1,(graph g hl p).property.2.1⟩

def siteSet (m j : ℕ) (L : Finset SlotIndex) (p : Sample F u r) :=
  L.biUnion fun i => (nodes (p i).val).image (act (frame m j i))

theorem graph_nodes (hl : Location m j u r L M) (p : Sample F u r) :
    nodes (graph g hl p).val = siteSet m j L p := by
  ext b
  rw [graph,Turn.assembled,siteSet,mem_biUnion]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,(L.equivFin.symm k).property,hk⟩
  rintro ⟨i,hi,hh⟩
  obtain ⟨k,hk⟩ := L.equivFin.symm.surjective ⟨i,hi⟩
  refine ⟨k,?_⟩
  change b ∈ (nodes (p (L.equivFin.symm k).val).val).image (act (frame m j (L.equivFin.symm k).val))
  rwa [hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
