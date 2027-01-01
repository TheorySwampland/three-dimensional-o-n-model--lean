module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Wall

/-! The original finite program, with a separate label chart on
each chain. The number of levels and the indexing of every cut
are those of the destination word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)

def initial : Diagram.Data (form (kinds (g.place w))) :=
  draw (kinds (g.place w)) g.word.2

def patch (i : Diagram.Chain (form (kinds (g.place w)))) :=
  g.pole (pick (chained (kinds (g.place w))) i)

def tag (B : Spacing) := labels b B (g.initial w) (Tree.data (g.place w)) (g.patch w) w

def state : Space J :=
  Source.value L (token J ∘ g.tag w b F.ratio) (Book.key D) (b.code F (g.place w))

def value := L (g.state w b L D F)

def rewriteAt := rule b L D F.ratio (g.initial w) (Tree.data (g.place w)) (g.patch w) w

theorem evaluates (h : Fit F) (hw : Legal F.protect F.ratio.val (g.place w).2) :
    Tree.Evaluates F.protect F.ratio.val (g.rewriteAt w b L D F)
      (Tree.nodes (g.place w)) (g.state w b L D F) :=
  (compatible b L D F.ratio (g.initial w) (Tree.data (g.place w)) (g.patch w) w
    (Tree.item_injective h.one F.ratio_ge hw)).evaluates
      (one_lt_two.trans_le (Book.bound h)) F.ratio_ge h.ratio hw

omit [Fintype κ] in
theorem tags (h : ∀ i, g.pole i = w) (B : Spacing) :
    g.tag w b B = b.labels B (Tree.data (g.place w)) := by
  have hp : (g.place w).2 = g.word.2 := by
    funext i
    exact (congrArg (fun u => item u w (g.word.2 i)) (h i)).trans (item_self _ _)
  have hx : g.initial w = Tree.data (g.place w) := by
    unfold initial Tree.data
    exact congrArg (draw (kinds (g.place w))) hp.symm
  unfold tag
  rw [hx]
  funext a
  cases a with
  | inl i => rfl
  | inr i =>
    rw [labels,show g.patch w i.1 = w from h _]
    exact Sum.inl.inj (item_self w (.inl _))

theorem ordinary (h : ∀ i, g.pole i = w) :
    g.state w b L D F = b.state L D F (g.place w) := by
  rw [state,g.tags w b h]
  rfl

theorem on_chart (hw : ‖w‖ = 1) (x : Family) :
    (single w hw x).value w b L D F = L (b.state L D F x) := by
  rw [value,ordinary _ w b L D F (fun _ => rfl),single_place]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
