module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Number

/-! A reading given recursively on the original containment forest satisfies the equations on its finite set of items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open Diagram (Shape Data Branch BranchInside)
open scoped Classical

variable {A B : ℝ} {σ : Shape} {x : Data σ}

variable {X : Type*} [CommMonoid X] {R : Item → X → X} {v : Branch σ → X}

def merge (A B : ℝ) (x : Data σ) (v : Branch σ → X) (p : Option (Branch σ)) : X :=
  ∏ j ∈ Diagram.Forest.children A B x univ p, v j

theorem item_product (hi : Function.Injective (item x)) {w : Item → X}
    (hw : ∀ i, w (item x i) = v i) (p : Option (Branch σ)) :
    product A B (items x) w (p.map (item x)) = merge A B x v p := by
  rw [product,item_children,prod_image hi.injOn]
  exact prod_congr rfl fun i _ => hw i

theorem build (hi : Function.Injective (item x))
    (hv : ∀ j, v j = R (item x j) (merge A B x v (some j))) :
    Evaluates A B R (items x) (merge A B x v none) := by
  let w := Function.extend (item x) v (fun _ => 1)
  have hw (i : Branch σ) : w (item x i) = v i := hi.extend_apply _ _ _
  refine ⟨w,?_,(item_product hi hw none).symm⟩
  intro y hy
  obtain ⟨i,rfl⟩ := mem_items.mp hy
  rw [hw,hv i]
  exact congrArg (R (item x i)) (item_product hi hw (some i)).symm

theorem build_draw {w : Family} (hA : 1 ≤ A) (hB : 1 ≤ B) (hw : Legal A B w.2)
    {v : Branch (form (kinds w)) → X}
    (hv : ∀ j, v j = R (item (data w) j) (merge A B (data w) v (some j))) :
    Evaluates A B R (nodes w) (merge A B (data w) v none) := by
  rw [← items_draw]
  exact build (item_injective hA hB hw) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
