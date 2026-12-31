module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Clear

/-! A change to one cell scale leaves all other labels fixed.
In the larger frame this is exactly an additional shrink of the
chosen input, even when that input already has old marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place

open Network Network.Flow Finset
open Mark.Tree (nodes_join nodes_scale)
open Mark.Book (Remote)
open Placement (place)
open Slot (Local Room scale shrinkBy)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {n : ℕ}
    {S T : Placement.Layout F u u n} {i : Fin n} {d : ℕ}

structure Align (S T : Placement.Layout F u u n) (i : Fin n) (d : ℕ) : Prop where
  center : T.center = S.center
  other : ∀ j, j ≠ i → T.scale j = S.scale j
  scale_eq : T.scale i = S.scale i * scale F d

namespace Align

variable (ha : Align S T i d) (x : Fin n → Local F u) (m : ℕ) (O : Family)
include ha

theorem same :
    Mark.Tree.nodes (rest T x i m O) = Mark.Tree.nodes (rest S x i m O) := by
  rw [rest,rest,nodes_join,nodes_join,nodes_scale,nodes_scale]
  refine congrArg (Mark.Tree.nodes O ∪ ·) (congrArg (Finset.image (Item.scale (scale F m))) ?_)
  ext a
  rw [omitted,omitted]
  exact exists_congr fun j => and_congr_right fun hj => by
    rw [Placement.Layout.families,Placement.Layout.families,ha.center,ha.other j hj]

theorem frame_act (a : Item) :
    act (frame S i m) (a.scale (scale F d)) = act (frame T i m) a := by
  have he : (frame S i m).2 * scale F d = (frame T i m).2 := by
    change (scale F m * S.scale i) * scale F d = scale F m * T.scale i
    rw [ha.scale_eq]
    exact Subtype.ext (mul_assoc _ _ _)
  have hz : (frame T i m).1 = (frame S i m).1 := by simp [frame,ha.center]
  rw [act,act,Mark.scale_item,he,hz]

theorem align_nodes (w : Local F u) :
    (Mark.Tree.nodes (join (socket S x i m O) (shrinkBy (scale F d) w.val))).image
      (act (frame S i m)) =
    Mark.Tree.nodes (join O (shrinkBy (scale F m) (T.assemble (Function.update x i w)).val)) := by
  rw [split_global,nodes_join,image_union,socket,restore,ha.same,nodes_scale,image_image]
  simp only [Function.comp_def,ha.frame_act]

end Align

variable (h : Room F u η γ) {O : Family} (hO : Remote F O)
    (S : Placement.Layout F u u n) (x : Fin n → Local F u) (i : Fin n) (m : ℕ)

theorem socket_nodes (w : Local F u) :
    (Mark.Tree.nodes (join (socket S x i m O) w.val)).image (act (frame S i m)) =
      Mark.Tree.nodes (join O (shrinkBy (scale F m) (S.assemble (Function.update x i w)).val)) := by
  rw [split_global,nodes_join,image_union,socket,restore]

include hO h in
theorem global_valid (w : Local F u) :
    Valid F (join O (shrinkBy (scale F m) w.val)) := by
  have hw := (Window.reduced h m w).property
  exact ⟨hO.join h.fit h.upper hw,Slot.tuned_join F hO.tuned hw.2.1⟩

include hO h in
theorem socket_valid (hc : Open S i) (w : Local F u) :
    Valid F (join (socket S x i m O) w.val) := by
  have hw := socket_remote hc h x m hO
  exact ⟨hw.join h.fit h.upper w.property,Slot.tuned_join F hw.tuned w.property.2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place
end
