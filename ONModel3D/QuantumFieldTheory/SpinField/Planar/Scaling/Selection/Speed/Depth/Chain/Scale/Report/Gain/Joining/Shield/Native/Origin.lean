module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Reading

/-! At an empty register the entire observation is evaluation of the initial slot on the original chart. This includes a signed initial measure with no atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet support fine width_real)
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
    {a m j k n₁ : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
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

theorem start_nodes (m : ℕ) (M₀ : Finset Site) (p : Sample F u r) :
    siteSet m 0 (slots M₀ ∅) p = nodes (p (start M₀)).val := by
  have hf : frame m 0 (start M₀) = (0,⟨1,one_pos⟩) := by
    simp [frame,start,Precision.Circuit.Prune.Display.step]
  simp only [siteSet,slots,biUnion_insert,biUnion_empty,union_empty,hf,
    Precision.Circuit.Exterior.act_identity,image_id]

theorem origin (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    (N₀ : ℕ) (z : Space F u r M₀) (x : View F u r) :
    experiment g η N₀ v z ∅ x = N.eval _ z (Stack.project g η M₀ v) := by
  have hl := initial m u r M₀
  rw [experiment,full_eq g hv hV hl (Nat.zero_le _)]
  have hf := (measured g η hl v).tested x (start M₀) (mem_insert_self ..)
  have hg : Tested (fun z => N.eval _ z (Stack.project g η M₀ v)) := ⟨_,fun _ => rfl⟩
  refine congrFun (point_ext η hf hg ?_) z
  intro w
  let p : Sample F u r := update (fun i : SlotIndex => Support.unit F u r i.2) (start M₀) w
  have he : p (start M₀) = w := update_self ..
  have hh := (measured g η hl v).agree
    (update x (start M₀) (Support.point η w)) (atoms η p) (by
      intro i hi
      obtain rfl : i = start M₀ := by simpa only [slots,mem_insert,notMem_empty,or_false] using hi
      rw [update_self,atoms,he])
  rw [hh,atomic g hl hv]
  refine Eq.trans ?_ ((Stack.project_point (X := M₀) g η w v).trans (hv _)).symm
  exact Joint.same_nodes hV (graph_valid g hl p) ⟨w.property.1,w.property.2.1⟩
    (by rw [graph_nodes,start_nodes,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
