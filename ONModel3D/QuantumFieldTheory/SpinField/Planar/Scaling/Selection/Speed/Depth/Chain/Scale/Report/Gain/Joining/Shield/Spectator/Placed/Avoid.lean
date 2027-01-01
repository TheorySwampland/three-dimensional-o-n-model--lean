module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Flat
import Mathlib.Tactic.Linarith

/-! A retained reading may occupy holes in a chart. Keep its protected sites apart from the actual slots. This separation survives refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery (Exterior Outside)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed Valid)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes)
open Mark.Tree (nodes nodes_join mem_nodes)
open Network.Flow.Slot (Mass Local)
open Precision
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    {L : Layout F u v n} {H : Layout F q u k}
    {D : Set Item} {W : Flow.Family}

def Avoid (L : Layout F u v n) (D : Set Item) : Prop :=
  ∀ a ∈ D, ∀ i, (L.scale i).val*u + F.protect * a.last F.ratio.val ≤ ‖a.center - L.center i‖

theorem Avoid.together (h : Avoid L D) (H : Layout F q u k) :
    Avoid (Visit.together L H) D := by
  intro a ha i
  let j := (finProdFinEquiv.symm i).1
  let b := (finProdFinEquiv.symm i).2
  have ht := norm_sub_le_norm_sub_add_norm_sub a.center (Visit.position L H j b) (L.center j)
  change (Visit.size L H j b).val*q + F.protect * a.last F.ratio.val ≤
    ‖a.center - Visit.position L H j b‖
  linarith only [h a ha j,ht,Visit.displacement L H j b]

def Far (L : Layout F u v n) (W : Flow.Family) : Prop :=
  Valid F W ∧ ∀ a ∈ nodes W, ∀ i,
    (L.scale i).val*u + F.protect * a.last F.ratio.val ≤ ‖a.center - L.center i‖

theorem Avoid.far (h : Avoid L D) (hv : Valid F W) (hw : ∀ i, W.2 i ∈ D) : Far L W := by
  refine ⟨hv,fun a ha => ?_⟩
  obtain ⟨i,rfl⟩ := mem_nodes.mp ha
  exact h _ (hw i)

def ApartFrom (F : Frame κ) (w z : Flow.Family) : Prop :=
  ∀ i j, Apart F.protect F.ratio.val (w.2 i) (z.2 j)

theorem Far.apart (h : Far L W) (x : Fin n → Slot.Local F u) :
    ApartFrom F W (L.assemble x).val := by
  intro i j
  have he := h.2 (W.2 i) (mem_nodes.mpr ⟨i,rfl⟩)
  let y := (L.assemble x).val.2 j
  have hy : y ∈ nodes (L.assemble x).val := mem_nodes.mpr ⟨_,rfl⟩
  rw [Layout.assemble,Letter.Period.Magnetic.Initial.Place.stack_mem] at hy
  obtain ⟨t,ht⟩ := hy
  obtain ⟨b,hb⟩ := mem_nodes.mp ht
  have hi := Letter.Period.Magnetic.Placement.inside_place (x t).property (L.center t) (L.scale t) b
  change ‖((L.families x t).2 b).center - L.center t‖ +
    F.protect * ((L.families x t).2 b).last F.ratio.val < _ at hi
  rw [hb] at hi
  unfold Apart
  refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius _)
  change _ + F.protect * y.last _ < ‖(W.2 i).center - y.center‖
  linarith only [hi,he t,norm_sub_le_norm_sub_add_norm_sub (W.2 i).center y.center (L.center t)]

theorem Far.join (h : Far L W) (x : Fin n → Slot.Local F u) :
    Valid F (Flow.join W (L.assemble x).val) :=
  ⟨Legal.join h.1.1 (L.assemble x).property.1 (fun i j => Or.inl (h.apart x i j)),
    Slot.tuned_join F h.1.2 (L.assemble x).property.2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
