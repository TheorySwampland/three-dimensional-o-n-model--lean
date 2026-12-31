module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Real

/-! A common affine change of frame transports all old marked
chains. Inserting the same chain in the new frame commutes with
the word-algebra action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place

open Network Network.Flow Finset
open Mark (Book Space Similar affine)
open Placement (shift place)
open Critical (Spacing)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (q : Sphere)

def act (i : Item) := shift q.1 (i.scale q.2)

def compose (a : Sphere) : Sphere := (q.1 + q.2.val • a.1,q.2*a.2)

theorem center (i : Item) : (act q i).center = q.2.val • i.center + q.1 := by
  rw [act,Placement.center_shift,Item.center_scale]

theorem last (B : ℝ) (i : Item) : (act q i).last B = q.2.val * i.last B := by
  rw [act,Placement.last_shift,Item.last_scale]

theorem injective : Function.Injective (act q) := by
  have hs (i : Item) : shift (-q.1) (shift q.1 i) = i := by cases i <;> simp [shift]
  exact (show Function.LeftInverse (shift (-q.1)) (shift q.1) from hs).injective.comp
    (Mark.Tree.scale_injective q.2)

theorem within {A B : ℝ} (x y : Item) :
    Within A B (act q x) (act q y) ↔ Within A B x y := by
  rw [act,act,Within,Placement.center_shift,Placement.center_shift,Placement.hole_shift,
    Placement.last_shift,add_sub_add_right_eq_sub]
  exact Mark.Tree.within_scale _ _ _

theorem nodes (w : Family) :
    Mark.Tree.nodes (place q.1 q.2 w) = (Mark.Tree.nodes w).image (act q) := by
  rw [Mark.Tree.nodes,Mark.Tree.nodes,image_image]
  rfl

omit [Algebra ℝ J] in
theorem affine_compose (a : Sphere) (y : Space J) :
    affine J q (affine J a y) = affine J (compose q a) y := by
  refine Mark.token_ext (U := (affine J q).comp (affine J a))
    (V := affine J (compose q a)) ?_ y
  intro i
  rw [AlgHom.comp_apply,Mark.affine_token,Mark.affine_token,Mark.affine_token]
  refine congrArg (Mark.token J) (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
  · change q.1 + q.2.val • (a.1 + a.2.val • i.1) =
      q.1 + q.2.val • a.1 + (q.2.val*a.2.val) • i.1
    rw [smul_add,smul_smul,add_assoc]
  exact (mul_assoc q.2.val a.2.val i.2.1.val).symm

variable (b : Book κ) (L : Space J →ₗ[J] J)
    [Fintype κ] (D : Module.End J (κ → J)) (hs : Similar L)

include hs

theorem erase (a : Sphere) (y : Space J) :
    affine J q (b.erase L D a y) = b.erase L D (compose q a) (affine J q y) := by
  have hf (i) : b.front J (compose q a) i = affine J q (b.front J a i) := by
    rw [← Book.affine_front b J a,affine_compose,Book.affine_front]
  have hr (i) : b.rear J (compose q a) i = affine J q (b.rear J a i) := by
    rw [← Book.affine_rear b J a,affine_compose,Book.affine_rear]
  have hm (i) : L (b.rear J (compose q a) i * affine J q y) = L (b.rear J a i * y) := by
    rw [hr,← map_mul,hs]
  simp only [Book.erase,map_sub,map_sum,map_smul,hf,hm]

theorem packet (B : Spacing) (a : Sphere) (x : Space J) (n : ℕ) :
    affine J q (b.packet L D B a x n) =
      b.packet L D B (compose q a) (affine J q x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Book.packet,Book.packet,erase q b L D hs,ih]
    have he : compose q (Book.sphere B a n) = Book.sphere B (compose q a) n :=
      Prod.ext rfl (Subtype.ext (mul_assoc _ _ _).symm)
    rw [he]

theorem rule (B : Spacing) (i : Item) (x : Space J) :
    b.rule L D B (Mark.token J) (act q i) (affine J q x) =
      affine J q (b.rule L D B (Mark.token J) i x) := by
  rcases i with ⟨z,r,j⟩ | ⟨z,r,n⟩
  · change Mark.token J (q.2.val • z + q.1,q.2*r,j) * affine J q x =
      affine J q (Mark.token J (z,r,j) * x)
    rw [map_mul,Mark.affine_token,add_comm]
    rfl
  change b.packet L D B (q.2.val • z + q.1,q.2*r) (affine J q x) (n+1) = _
  rw [add_comm]
  exact (packet q b L D hs B (z,r) x (n+1)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Place
end
