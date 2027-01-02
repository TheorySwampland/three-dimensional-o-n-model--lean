module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Split

/-! A cut separates the region containing the added sites from its complement. Every subdomain inherits the same cut. -/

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
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {U A H : Finset Site}

structure Gate (r u : ℝ) (Y U H : Finset Site) : Prop where
  inside : Y ⊆ H
  gap : ∀ i ∈ H, ∀ j ∈ U \ H, u + u ≤ ‖r • embed i - r • embed j‖

def Reached (r u : ℝ) (Y X A : Finset Site) : Prop :=
  ∀ H, Gate r u Y (X ∪ A) H → A ⊆ H

theorem restricted_room (g : Gate r u Y U H) (hv : V ⊆ U) :
    RoomFor r u u u (V ∩ H) (V \ H) V := by
  refine ⟨inter_subset_left,sdiff_subset,le_rfl,le_rfl,fun i hi j hj => ?_⟩
  exact g.gap i (mem_inter.mp hi).2 j
    (mem_sdiff.mpr ⟨hv (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)

theorem extended_room (g : Gate r u Y U H) (hv : V ⊆ U) :
    RoomFor r u u u ((V ∩ H) ∪ Y) (V \ H) (V ∪ Y) := by
  refine ⟨union_subset_union inter_subset_left (Subset.refl Y),sdiff_subset.trans subset_union_left,
    le_rfl,le_rfl,fun i hi j hj => ?_⟩
  have hh := union_subset (show V ∩ H ⊆ H from inter_subset_right) g.inside
  exact g.gap i (hh hi) j (mem_sdiff.mpr ⟨hv (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)

theorem restricted_sites (V H : Finset Site) :
    ∀ i ∈ V, i ∈ V ∩ H ↔ i ∉ V \ H := by
  intro i hi
  simp [hi]

theorem extended_sites (g : Gate r u Y U H) (V : Finset Site) :
    ∀ i ∈ V ∪ Y, i ∈ (V ∩ H) ∪ Y ↔ i ∉ V \ H := by
  intro i hi
  by_cases hy : i ∈ Y
  · simp [hy,g.inside hy]
  have hv := (mem_union.mp hi).resolve_right hy
  simp [hv,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
