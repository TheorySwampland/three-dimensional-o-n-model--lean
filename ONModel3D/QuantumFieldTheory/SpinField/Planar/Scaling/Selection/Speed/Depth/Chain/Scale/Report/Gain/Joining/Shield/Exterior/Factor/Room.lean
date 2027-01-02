module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Reindex

/-! Restrict a separated region to any subset of the additional sites. The membership test still detects the unchanged component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {U S : Finset Site}

variable {H : Finset Site}

theorem sub_room (h : RoomFor r u u u X V H) (g : RoomFor r u u u U V (H ∪ Y))
    (hx : X ⊆ U) (hy : Y ⊆ U) (hS : S ⊆ Y) :
    RoomFor r u u u (X ∪ S) V (H ∪ S) :=
  ⟨union_subset_union h.fst (Subset.refl _),h.snd.trans subset_union_left,le_rfl,le_rfl,
    fun i hi => g.gap i (union_subset hx (hS.trans hy) hi)⟩

theorem sub_separated (h : RoomFor r u u u X V H)
    (hV : ∀ j ∈ H, j ∈ X ↔ j ∉ V) (hy : Disjoint H Y) (hS : S ⊆ Y) :
    ∀ j ∈ H ∪ S, j ∈ X ∪ S ↔ j ∉ V := by
  intro j hj
  by_cases h' : j ∈ S
  · exact ⟨fun _ hj' => disjoint_left.mp hy (h.snd hj') (hS h'),fun _ => mem_union_right X h'⟩
  simpa only [mem_union,or_iff_left h'] using hV j ((mem_union.mp hj).resolve_right h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
