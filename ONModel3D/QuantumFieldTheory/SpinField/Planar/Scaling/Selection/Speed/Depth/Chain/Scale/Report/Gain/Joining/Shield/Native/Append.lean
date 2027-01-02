module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Reading

/-! At the level of entry the new row retains all of its physical coordinates. The entire preceding record forms the exterior graph. -/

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

abbrev Samples (F : Frame κ) (u r : ℝ) := ∀ X, Fiber F u r X

def insertRow (p : Sample F u r) (k : ℕ) (w : Samples F u r) : Sample F u r :=
  fun i => if i.1 = k then w i.2 else p i

theorem atom_put (η : Wide) (p : Sample F u r) (k : ℕ) (w : Samples F u r) :
    put (atoms η p) k (points η w) = atoms η (insertRow p k w) := by
  funext i
  by_cases h : i.1 = k <;> simp [put,atoms,points,insertRow,h]

theorem append_slots (M₀ : Finset Site) (L : Finset SlotIndex)
    (j : ℕ) (T : Finset (Finset Site)) :
    slots M₀ (append L j T) = append (slots M₀ L) j T := by
  ext i
  rw [mem_append,append,mem_union,mem_image]

theorem append_nodes (m : ℕ) (hl : Fresh L (j+1)) (hT : Packet H T)
    (p : Sample F u r) (w : Samples F u r) :
    siteSet m j (append L j T) (insertRow p (j+1) w) =
      siteSet m j L p ∪ nodes (Stack.combined hT w) := by
  ext b
  have hb : b ∈ nodes (Stack.combined hT w) ↔ ∃ X ∈ T, b ∈ nodes (w X).val :=
    Joint.stack_sites hT (fun X => (w X).val) b
  rw [mem_union,hb,siteSet,siteSet,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hb⟩
    rcases mem_union.mp hi with hi|hi
    · exact .inl ⟨i,hi,by rwa [insertRow,ite_eq_right (hl _ hi)] at hb⟩
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    exact .inr ⟨X,hX,by
      simpa only [insertRow,ite_true,last_frame,Precision.Circuit.Exterior.act_identity,image_id] using hb⟩
  rintro (⟨i,hi,hb⟩|⟨X,hX,hb⟩)
  · exact ⟨i,mem_union_left _ hi,by rwa [insertRow,ite_eq_right (hl _ hi)]⟩
  exact ⟨_,mem_union_right _ (mem_image_of_mem (Prod.mk (j+1)) hX),by
    simpa only [insertRow,ite_true,last_frame,Precision.Circuit.Exterior.act_identity,image_id] using hb⟩

theorem append_read (hv : Stack.Matches F η v V) (hl : Fresh L (j+1))
    (hT : Packet H T) (h : Location m j u r (append L j T) B)
    (p : Sample F u r) (w : Samples F u r) :
    ∃ z : Fiber F u r B,
      read g η h v (put (atoms η p) (j+1) (points η w)) = V z.val ∧
      nodes z.val = siteSet m j L p ∪ nodes (Stack.combined hT w) := by
  rw [atom_put,atomic g _ hv]
  exact ⟨_,rfl,(graph_nodes g h _).trans (append_nodes _ hl hT p w)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
