module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Block

/-! Read the occupied supports of a packet from the exact local factors, in any compatible enumeration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered)
open Register (lattice)
open Translation.Packet (packets mem_packets)

variable {H δ : ℝ} {m n : ℕ} {B : Finset Site} {D : Finset (Finset Site)}
    (g : Cluster.Scheme F u r H δ m n) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000

variable {T : Finset Site}
    (a : ∀ X : Finset Site, X ⊆ T → Space F (r*(1/2+δ)) r X)
    (z : Input F u (r*(1/2+δ)) r B)

variable {g η a z}

theorem occupied (hs : Splits g η a)
    (hu : Same η (a ∅ (empty_subset T)) (Support.point η (Support.unit F (v₀) r ∅)))
    (h : Register.Packet H D) (ht : Register.support D ⊆ T)
    (hz : ∀ X, ∀ hx : X ∈ D, Same η (a X ((Register.subset_support hx).trans ht)) (z (.group X))) :
    Same η (a (Register.support D) ht) (Action.active g η h z) := by
  induction D using Finset.induction_on with
  | empty =>
    have he : Register.support ∅ = ∅ := by rw [Register.support,biUnion_empty]
    have hp := Action.render_active (B := B) g η h
    rw [image_empty] at hp
    exact block_unit hu he hp ht
  | @insert Z D hZ ih =>
    have hs' := support_add Z D
    have hd := h.mono (subset_insert Z D)
    have hh : Z ∪ Register.support D ⊆ T := hs' ▸ ht
    have hy : Register.support D ⊆ T := subset_union_right.trans hh
    have hz' : Port.group Z ∉ D.image Port.group := by
      intro he
      obtain ⟨Y,hY,he⟩ := mem_image.mp he
      exact hZ (Port.group.inj he ▸ hY)
    have hp := Action.render_active (B := B) g η h
    rw [image_insert] at hp
    exact block_add hs (subset_union_left.trans hh) hy (apart_add hZ h) hs'.symm hz'
      (Action.render_active g η hd) hp (hz Z (mem_insert_self Z D))
      (ih hd hy (fun X hx => hz X (mem_insert_of_mem hx))) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
