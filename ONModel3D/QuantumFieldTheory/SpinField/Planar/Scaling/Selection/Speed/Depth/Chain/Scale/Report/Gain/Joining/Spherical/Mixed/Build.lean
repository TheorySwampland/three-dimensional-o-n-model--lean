module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Inside

/-! Evaluate a transported interior by the ordinary forest rule.
Only nodes of this interior need be represented by the new map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Network.Diagram
namespace Interior

variable {s : Shape} {A B : ℝ} {x : Data s} {π : Branch s → Item}
    {i j k : Branch s}

variable {X : Type} [CommMonoid X] {v : Branch s → X} {R : Item → X → X}
    (h : Copy A B x i π)

include h

theorem Copy.product {w : Item → X} (hw : ∀ j ∈ domain A B x i, w (π j) = v j)
    {S : Finset (Branch s)} (hs : S ⊆ domain A B x i) :
    (∏ z ∈ S.image π, w z) = ∏ j ∈ S, v j := by
  rw [prod_image (show Set.InjOn π (S : Set _) from fun _ ha _ hb he =>
    h.one (hs ha) (hs hb) he)]
  exact prod_congr rfl fun j hj => hw j (hs hj)

theorem Copy.evaluates (hA : 1 < A) (hB : A^2 < B)
    (hv : ∀ j ∈ domain A B x i, v j = R (π j) (Tree.merge A B x v (some j))) :
    Tree.Evaluates A B R ((domain A B x i).image π) (Tree.merge A B x v (some i)) := by
  let S := domain A B x i
  let f : ↥S → Item := fun t => π t.val
  have hf : Function.Injective f := fun a b he => Subtype.ext (h.one a.property b.property he)
  let w := Function.extend f (v ∘ Subtype.val) (fun _ => 1)
  have hw (j) (hj : j ∈ S) : w (π j) = v j :=
    hf.extend_apply (v ∘ Subtype.val) (fun _ => 1) ⟨j,hj⟩
  refine ⟨w,?_,?_⟩
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [hw _ hj,hv _ hj,Tree.product,h.children hA hB hj]
    refine congrArg _ (h.product hw ?_).symm
    intro k hk
    exact mem.mpr ((Forest.child_inside hk).trans hA hB (mem.mp hj))
  rw [Tree.product,h.roots]
  exact (h.product hw (fun _ hk => mem.mpr (Forest.child_inside hk))).symm

end Interior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
