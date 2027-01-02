module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Gap

/-! One common test comparison for the left or right component. At a nonbulk item only a hit of an actual small ball changes its tag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber)
open Precision.Circuit.Board (RoomFor)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open Translation.Reversal
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C δ : ℝ} {X Y U S R : Finset Site}
    {η θ a : Wide} {n : ℕ}
    {f : Table.Map (Mark F u r U)} {g : Table.Map (Mark F u r X)}
set_option maxHeartbeats 800000

def Next (X S B : Finset Site) := B = S ∨ ∃ x ∈ X, B = insert x S

theorem Next.part {B : Finset Site} (hs : S ⊆ X) (h : Next X S B) : B ⊆ X := by
  rcases h with rfl|⟨x,hx,rfl⟩
  · exact hs
  exact insert_subset hx hs

def Section (a : Wide) (S R : Finset Site) (y : Fiber F v r Y)
    (f : Table.Map (Mark F u r U)) (g : Table.Map (Mark F u r X)) :=
  ∀ T, Next X S T → ∀ (w : Fiber F u r X) (z : Fiber F u r U),
    nodes z.val = nodes w.val ∪ nodes y.val →
    Slot.price F a.val z.val * f (T ∪ R,z) =
      Slot.price F a.val y.val * (Slot.price F a.val w.val * g (T,w))

namespace Section

variable {y : Fiber F v r Y} (H : Section a S R y f g)
include H

theorem linked {x z : Site}
    (h : x ∈ X ∧ z ∈ U ∧ x = z ∨ x ∉ X ∧ z ∉ U) :
    Diamond.Linked F u r X U y.val (Slot.price F a.val y.val)
      (Component.paid a (test S g) x) (Component.paid a (test (S ∪ R) f) z) := by
  intro w v hw hv he
  rw [Component.paid,dite_eq_left hv,Component.paid,dite_eq_left hw,test_apply,test_apply]
  rcases h with ⟨hx,hz,rfl⟩|⟨hx,hz⟩
  · rw [ite_eq_left hz,ite_eq_left hx,← insert_union]
    exact H _ (.inr ⟨x,hx,rfl⟩) ⟨w,hw⟩ ⟨v,hv⟩ he
  rw [ite_eq_right hz,ite_eq_right hx]
  exact H _ (.inl rfl) ⟨w,hw⟩ ⟨v,hv⟩ he

theorem matched (h : RoomFor r u v u X Y U)
    (hf : Fit F) (hr : 0 < r) (hδ : u+δ ≤ r) {Z : Finset Site}
    (hL : Passive.Legal Z a f) :
    Match δ a y.val (Slot.price F a.val y.val) (test S g) (test (S ∪ R) f) := by
  refine ⟨⟨h.fst,Region.remote h y.property,y.property.1⟩,symmetric hL _,
    fun x hx => H.linked (.inl ⟨hx,h.fst hx,rfl⟩),?_⟩
  intro w hw i hi
  apply H.linked
  rcases Address.active hf hr hδ h.fst hw hi with ⟨hp,hx,he⟩|⟨hp,hx⟩
  · exact .inl ⟨he.symm ▸ hx,hp,he⟩
  exact .inr ⟨hx,hp⟩

end Section

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Merge
end
