module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Margin

/-! Split a fixed exterior diagram by assigning each leg to a supporting site. The two selected families carry exactly the nodes of the original one. -/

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

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {H A Z U Y₀ Y₁ : Finset Site} {n : ℕ}

open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Carrier)

def select (z : Flow.Family) (s : Finset (Fin z.1)) : Flow.Family :=
  ⟨s.card,fun j => z.2 (s.equivFin.symm j).val⟩

theorem mem_select (z : Flow.Family) (s : Finset (Fin z.1)) (i : Item) :
    i ∈ nodes (select z s) ↔ ∃ k ∈ s, z.2 k = i := by
  rw [mem_nodes]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,(s.equivFin.symm k).property,hk⟩
  rintro ⟨k,hk,he⟩
  refine ⟨s.equivFin ⟨k,hk⟩,?_⟩
  change z.2 (s.equivFin.symm (s.equivFin ⟨k,hk⟩)).val = i
  rw [Equiv.symm_apply_apply]
  exact he

theorem selection (z : Fiber F u r Y) (s : Finset (Fin z.val.1))
    (e : Fin z.val.1 → Site)
    (he : ∀ k, ‖(z.val.2 k).center - r • embed (e k)‖ +
      F.protect * (z.val.2 k).last F.ratio.val < u)
    (hm : ∀ i ∈ s, e i ∈ A) :
    Carrier F u r A (select z.val s) := by
  refine ⟨fun i j hij => z.property.1 ?_,fun i => z.property.2.1 _,fun i =>
    ⟨_,hm _ (s.equivFin.symm i).property,he _⟩⟩
  exact fun h => hij (s.equivFin.symm.injective (Subtype.ext h))

theorem extract (z : Fiber F u r Y) (H : Finset Site) :
    ∃ (z₀ : Fiber F u r (Y ∩ H)) (z₁ : Fiber F u r (Y \ H)),
      nodes z.val = nodes z₀.val ∪ nodes z₁.val := by
  choose e hY he using z.property.2.2
  let s := univ.filter (fun i => e i ∈ H)
  let t := univ.filter (fun i => e i ∉ H)
  refine ⟨⟨_,selection z s e he (fun i hi => mem_inter.mpr ⟨hY i,(mem_filter.mp hi).2⟩)⟩,
    ⟨_,selection z t e he (fun i hi => mem_sdiff.mpr ⟨hY i,(mem_filter.mp hi).2⟩)⟩,?_⟩
  ext i
  rw [mem_union,mem_select,mem_select,mem_nodes]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hm : e k ∈ H
    · exact .inl ⟨k,mem_filter.mpr ⟨mem_univ _,hm⟩,hk⟩
    exact .inr ⟨k,mem_filter.mpr ⟨mem_univ _,hm⟩,hk⟩
  rintro (⟨k,_,hk⟩ | ⟨k,_,hk⟩) <;> exact ⟨k,hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
