module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate

/-! Translation and dilation preserve the ancestry of the nodes. The same transport applies to a complete packet of concentric walls. -/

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

def move (g : Sphere) (i : Item) := Placement.shift g.1 (Item.scale g.2 i)

theorem relabel (A B : ℝ) (s : Finset Item) (g : Sphere) : Refine.Relabel A B s (move g) := by
  have hi : Function.Injective (Placement.shift g.1) := by
    refine Function.LeftInverse.injective (g := Placement.shift (-g.1)) ?_
    rintro (⟨x,r⟩|⟨x,r⟩) <;> simp [Placement.shift]
  refine ⟨(hi.comp (Network.Flow.Mark.Tree.scale_injective g.2)).injOn,fun i _ j _ => ?_⟩
  simpa only [move,Within,Placement.center_shift,Placement.last_shift,Placement.hole_shift,
    add_sub_add_right_eq_sub] using (Network.Flow.Mark.Tree.within_scale (A := A) (B := B) g.2 i j)

theorem nodes_place (g : Sphere) (O : Family) :
    nodes (Placement.place g.1 g.2 O) = (nodes O).image (move g) := by
  rw [nodes,nodes,image_image]
  rfl

include hV hH

theorem packet_move (q : Sphere) (y : Point 2) (B : Spacing) (hz : Tracks g z' z) (n : ℕ) :
    Tracks g (packet (physical b V (H (point g y)) D D₁) B (point g y) (ball g q) z' n)
      (packet (physical b V (H y) D D₁) B y q z n) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [packet,packet,ball_packet,hit_ball]
    exact pass b D D₁ hV hH _ _ ih y

theorem rule_move (y : Point 2) (B : Spacing) (i : Item) (hz : Tracks g z' z) :
    Tracks g (rule (physical b V (H (point g y)) D D₁) (token J) B (point g y) (move g i) z')
      (rule (physical b V (H y) D D₁) (token J) B y i z) := by
  rcases i with ⟨x,a,j⟩|⟨x,a,n⟩
  · have he : move g (.inl (x,a,j)) = .inl (placeLeg g (x,a,j)) :=
      congrArg Sum.inl (Prod.ext (add_comm (g.2.val • x) g.1) rfl)
    rw [he,rule,rule,← Network.Flow.Mark.affine_token]
    exact (Tracks.leaf _ _).mul hz
  have he : move g (.inr (x,a,n)) = .inr (point g x,g.2*a,n) :=
    congrArg Sum.inr (Prod.ext (add_comm (g.2.val • x) g.1) rfl)
  rw [he]
  exact packet_move b D D₁ hV hH (x,a) y B hz (n+1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine
end
