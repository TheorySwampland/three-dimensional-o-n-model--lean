module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate

/-! Similarity of the printed reference transports the entire marked family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Letter.Period.Magnetic.Placement
open QFTInfra.Foundation (Point)
open scoped Classical

private theorem shift_injective (b : Point 2) : Function.Injective (shift b) := by
  apply Function.LeftInverse.injective (g := shift (-b))
  rintro (⟨x,a,i⟩ | ⟨x,a,n⟩)
  · exact congrArg Sum.inl (Prod.ext (add_neg_cancel_right x b) rfl)
  exact congrArg Sum.inr (Prod.ext (add_neg_cancel_right x b) rfl)

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] {b : Book κ}
    {F : Frame κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {R : Family → J}

theorem moved (hf : Fit F) (hs : Similar L) (h : b.Printed L D F R) :
    Joint.Density.Moved F R := by
  intro g _ w v hw hv he
  subst v
  let f := shift g.1 ∘ Item.scale g.2
  have hi : Function.Injective f := (shift_injective _).comp (Tree.scale_injective _)
  have hr (x y) : Within F.protect F.ratio.val (f x) (f y) ↔ Within F.protect F.ratio.val x y := by
    refine Iff.trans ?_ (Tree.within_scale g.2 x y)
    simp only [f,Function.comp_apply,Within,center_shift,last_shift,hole_shift,
      add_sub_add_right_eq_sub]
  have hn : Tree.nodes (Letter.Period.Magnetic.Placement.place g.1 g.2 w) = (Tree.nodes w).image f := by
    rw [Tree.nodes,Tree.nodes,Finset.image_image]
    rfl
  have heval := (b.evaluates L D hf hw.legal).image (affine J g).toMonoidHom
    (R' := b.rule L D F.ratio (token J)) hi hr (fun i _ => b.affine_rule L g D hs _ i)
  rw [← hn] at heval
  have eq := heval.unique (b.evaluates L D hf hv.legal) hf.one F.ratio_ge
  rw [b.state_eq L D h hv.legal hv.tuned,b.state_eq L D h hw.legal hw.tuned,← eq]
  exact hs g _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
