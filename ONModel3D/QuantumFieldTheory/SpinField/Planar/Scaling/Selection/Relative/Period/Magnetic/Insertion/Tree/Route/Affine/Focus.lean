module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Forest

/-! The physical root is a cubic density under simultaneous translation and dilation. In particular focusing the diagram at an insertion sphere transports that reading to the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine

open Finset
open Network.Flow (Item Family Sphere Within Legal Fit Frame)
open Network.Flow.Mark (Book Leg Space token affine Similar placeLeg)
open Network.Flow.Mark.Tree (children mem_children product branch_induction Old nodes)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {J : Type} [CommRing J] [Algebra ℝ J] {g : Sphere} {y : Point 2}
  {z z' w w' : Branch (Space J) Sphere}

variable {κ : Type} [Fintype κ] (b : Book κ) {V : Space J →ₗ[J] J}
    {H : Point 2 → Space J →ₗ[J] J} (D : Module.End J (κ → J)) (D₁ : Matrix κ κ J)
    (hV : Similar V) (hH : Covariant H)

open Network.Flow.Room (of_fit place_focus)

variable {F : Frame κ}
include hV hH

theorem place (hf : Fit F) (g : Sphere) (y : Point 2) (O : Family) :
    (g.2.val^3) • (Template.read V (H (point g y))).root
      (sample b V (H (point g y)) D D₁ (point g y) F (Placement.place g.1 g.2 O)) =
      (Template.read V (H y)).root (sample b V (H y) D D₁ y F O) := by
  have ht := tracks_forest (of_fit hf).one (of_fit hf).large.le (relabel _ _ (nodes O) g)
    (rule (physical b V (H (point g y)) D D₁) (token J) F.ratio (point g y))
    (rule (physical b V (H y) D D₁) (token J) F.ratio y)
    (g := g) (fun i _ _ h => rule_move b D D₁ hV hH y F.ratio i h)
  rw [← nodes_place] at ht
  exact ht.root hV hH y

theorem focus (hf : Fit F) (g : Sphere) (O : Family) :
    (g.2.val^3) • (Template.read V (H g.1)).root (sample b V (H g.1) D D₁ g.1 F O) =
      (Template.read V (H 0)).root (sample b V (H 0) D D₁ 0 F (Network.Flow.Room.focus g O)) := by
  have h := place b D D₁ hV hH hf g 0 (Network.Flow.Room.focus g O)
  rwa [place_focus,show point g 0 = g.1 by rw [point,smul_zero,add_zero]] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine
end
