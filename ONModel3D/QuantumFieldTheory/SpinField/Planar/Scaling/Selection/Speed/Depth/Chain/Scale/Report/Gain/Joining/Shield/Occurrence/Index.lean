module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Position

/-! Use the item and the level along its own chain as the intrinsic name of a mark. No numerical index is compared across different diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start

open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}

def position (w : Flow.Family) (i : Item) :=
  if h : i ∈ nodes w then (mem_nodes.mp h).choose.val else 0

def number (w : Flow.Family) (i : Item) (k : ℕ) := Nat.pair (position w i) k

theorem index (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) (a : Fin w.1) :
    position w (w.2 a) = a.val := by
  have he : w.2 a ∈ nodes w := mem_nodes.mpr ⟨a,rfl⟩
  rw [position,dite_eq_left he]
  exact congrArg Fin.val
    (Network.Flow.Mark.Tree.injective hf.one F.ratio_ge hw (mem_nodes.mp he).choose_spec)

theorem leg (hi : i ∈ nodes w) : Contact.leg w (position w i) = i := by
  rw [Contact.leg,position,dite_eq_left hi,slot_eq]
  exact (mem_nodes.mp hi).choose_spec

theorem point (hi : i ∈ points w) : IsPoint w (position w i) := by
  obtain ⟨h,h₀⟩ := mem_filter.mp hi
  exact ⟨by rw [position,dite_eq_left h]; exact Fin.isLt _,
    (congrArg Item.marks (leg h)).trans h₀⟩

theorem slot_number (hi : i ∈ nodes w) (k : ℕ) : slot w (number w i k) = i := by
  rw [number,position,dite_eq_left hi,slot_eq]
  exact (mem_nodes.mp hi).choose_spec

theorem mark (hi : i ∈ nodes w) (hk : k < i.marks) : IsMark w (number w i k) := by
  rw [IsMark,slot_number hi,number,Nat.unpair_pair]
  exact (Room.mark_lt_iff _ _).mp hk

theorem level (w : Flow.Family) (i : Item) (k : ℕ) :
    (Nat.unpair (number w i k)).2 = k := by rw [number,Nat.unpair_pair]

theorem sum_point (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (f : ℕ → ℝ) :
    (∑ m ∈ range w.1, if IsPoint w m then f m else 0) = ∑ i ∈ points w, f (position w i) := by
  rw [← point_sum hf hw,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun a _ => by rw [Contact.leg,slot_eq,index hf hw]

theorem sum_mark (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (f : ℕ → ℝ) :
    ∑ m ∈ markSet w, f m = ∑ i ∈ nodes w, ∑ k ∈ range i.marks, f (number w i k) := by
  rw [markSet,sum_biUnion,nodes,sum_image
    (Network.Flow.Mark.Tree.injective hf.one F.ratio_ge hw).injOn]
  · refine sum_congr rfl fun a _ => ?_
    have hinj : Function.Injective (Nat.pair a.val) := by
      intro x y he
      have h := congrArg Nat.unpair he
      rw [Nat.unpair_pair,Nat.unpair_pair] at h
      exact (Prod.mk.inj h).2
    simp only [sum_image hinj.injOn,number,index hf hw]
  intro a _ b _ hab
  refine disjoint_left.mpr fun m hm hm' => ?_
  obtain ⟨j,_,rfl⟩ := mem_image.mp hm
  obtain ⟨l,_,he⟩ := mem_image.mp hm'
  have h := congrArg Nat.unpair he
  rw [Nat.unpair_pair,Nat.unpair_pair] at h
  exact hab (Fin.ext (Prod.mk.inj h).1.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
