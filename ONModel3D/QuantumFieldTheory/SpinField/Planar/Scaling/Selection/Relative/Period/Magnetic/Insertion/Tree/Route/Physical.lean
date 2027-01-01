module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State

/-! Use the actual magnetic words and the dual matrix in every wall. The correction is the negative variation of the dual matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset Network Network.Flow
open Network.Flow.Mark (Book Leg Space token)
open Network.Flow.Mark.Tree (nodes mem_nodes product branch_induction mem_children)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (V H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (D₁ : Matrix κ κ J) (y : Point 2)
    {w : Flow.Family} {F : Frame κ}

def physical (g : Flow.Sphere) : Template (Space J) J κ where
  front := b.front J g
  rear j := V.comp (LinearMap.mul J _ (b.rear J g j))
  moved j := H.comp (LinearMap.mul J _ (b.rear J g j))
  dual i j := Book.entry D i j
  correction := D₁

def sample (F : Frame κ) (w : Flow.Family) : Branch (Space J) Flow.Sphere :=
  value (physical b V H D D₁) (token J) F.protect F.ratio y w

theorem erase_eq (g : Flow.Sphere) (x : Space J) :
    (physical b V H D D₁ g).wall.erase x = b.erase V D g x := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
