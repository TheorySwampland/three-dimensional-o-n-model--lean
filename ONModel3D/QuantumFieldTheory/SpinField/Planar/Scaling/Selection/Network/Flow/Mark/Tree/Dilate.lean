module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Scale

/-! Dilation commutes with the tree evaluation whenever it commutes with each individual item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

open Critical (Spacing)
open Slot (shrinkBy)

theorem scale_injective (a : Spacing) : Function.Injective (Item.scale a) := by
  let b : Spacing := ⟨a.val⁻¹,inv_pos.mpr a.property⟩
  have he : b*a = Frame.unit.2 := Subtype.ext (inv_mul_cancel₀ a.property.ne')
  refine Function.LeftInverse.injective (g := Item.scale b) ?_
  intro i
  rw [scale_item,he]
  exact scale_one one_pos _

theorem within_scale (a : Spacing) (x y : Item) :
    Within A B (x.scale a) (y.scale a) ↔ Within A B x y := by
  rw [Within,Within,Item.distance_scale,Item.last_scale,Item.hole_scale,mul_left_comm A,
    ← mul_add,mul_lt_mul_iff_right₀ a.property]

theorem nodes_scale (a : Spacing) (w : Family) :
    nodes (shrinkBy a w) = (nodes w).image (Item.scale a) := by
  rw [nodes,nodes,image_image]
  rfl

theorem Evaluates.dilate {X : Type*} [CommMonoid X] {w : Family}
    {R : Item → X → X} {x : X} (h : Evaluates A B R (nodes w) x)
    (a : Spacing) (G : X →* X) (he : ∀ i y, R (i.scale a) (G y) = G (R i y)) :
    Evaluates A B R (nodes (shrinkBy a w)) (G x) := by
  rw [nodes_scale]
  exact h.image G (scale_injective a) (within_scale a) (fun i _ => he i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
