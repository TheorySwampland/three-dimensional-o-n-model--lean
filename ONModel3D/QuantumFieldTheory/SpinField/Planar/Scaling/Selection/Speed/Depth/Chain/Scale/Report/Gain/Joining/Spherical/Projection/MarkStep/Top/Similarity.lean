module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Retune
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate

/-! Similarity acts on the entire local state, before contraction against the exterior row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} [Fintype κ] {F F' : Frame κ} {b : Book κ}
    {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ u : ℝ}
    {U : Atlas.Space} {w y : Family} {M : Model F} {K : ℝ} {ρ t : Spacing}

open Mixed.Terminal (Same Smaller chart edit magnify law_changes)

open Letter.Period.Magnetic.Placement (shift place center_shift last_shift hole_shift)

theorem transformed (p : Grade.Sample l b η C A Δ) (hf : Fit F) (g : Sphere)
    (hw : Legal F.protect F.ratio.val w.2) :
    b.state p.L p.D F (Letter.Period.Magnetic.Placement.place g.1 g.2 w) = affine ℝ g (b.state p.L p.D F w) := by
  have hs : Similar p.L := Grade.law_similar p.data.conformal
  have hι : Function.Injective (Letter.Period.Magnetic.Placement.shift g.1) := by
    apply Function.LeftInverse.injective (g := Letter.Period.Magnetic.Placement.shift (-g.1))
    rintro (⟨x,a,i⟩ | ⟨x,a,n⟩)
    · exact congrArg Sum.inl (Prod.ext (add_neg_cancel_right x g.1) rfl)
    exact congrArg Sum.inr (Prod.ext (add_neg_cancel_right x g.1) rfl)
  let f := Letter.Period.Magnetic.Placement.shift g.1 ∘ Item.scale g.2
  have hi : Function.Injective f := hι.comp (Tree.scale_injective _)
  have hr (x y) : Within F.protect F.ratio.val (f x) (f y) ↔ Within F.protect F.ratio.val x y := by
    refine Iff.trans ?_ (Tree.within_scale g.2 x y)
    simp only [f,Function.comp_apply,Within,center_shift,last_shift,hole_shift,
      add_sub_add_right_eq_sub]
  have hn : Tree.nodes (Letter.Period.Magnetic.Placement.place g.1 g.2 w) = (Tree.nodes w).image f := by
    rw [Tree.nodes,Tree.nodes,Finset.image_image]
    rfl
  have heval := (b.evaluates p.L p.D hf hw).image (affine ℝ g).toMonoidHom
    (R' := b.rule p.L p.D F.ratio (token ℝ)) hi hr (fun i _ => b.affine_rule p.L g p.D hs _ i)
  rw [← hn] at heval
  exact (heval.unique (b.evaluates p.L p.D hf
    (Letter.Period.Magnetic.Placement.legal_place _ _ hw)) hf.one F.ratio_ge).symm

theorem anchor (p : Grade.Sample l b η C A Δ) (hf : Fit F) (z : Anchor U)
    (ρ : Spacing) (hw : Legal F.protect F.ratio.val w.2) :
    (Footprint.realize z ρ w).state z.pole b p.L p.D F =
      affine ℝ (z.center,ρ) (b.state p.L p.D F w) := by
  change (Graph.single z.pole z.norm (Letter.Period.Magnetic.Placement.place z.center ρ w)).state z.pole b p.L p.D F = _
  rw [Graph.ordinary _ z.pole b p.L p.D F (fun _ => rfl),Graph.single_place]
  exact transformed p hf (z.center,ρ) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top
end
