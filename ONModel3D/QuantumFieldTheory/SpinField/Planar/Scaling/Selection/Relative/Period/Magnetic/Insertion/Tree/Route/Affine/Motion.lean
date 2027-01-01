module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Focus

/-! Move the observation and each sphere by a common similarity. Each decision to pass through an interior is unchanged. -/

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

def point (g : Sphere) (y : Point 2) : Point 2 := g.1 + g.2.val • y

def ball (g q : Sphere) : Sphere := (point g q.1,g.2*q.2)

def Covariant (H : Point 2 → Space J →ₗ[J] J) : Prop :=
  ∀ (y : Point 2) (g : Sphere) (x : Space J),
    (g.2.val^3) • H (point g y) (affine J g x) = H y x

theorem hit_ball (g q : Sphere) (y : Point 2) : hit (point g y) (ball g q) = hit y q := by
  change decide (radius (g.1 + g.2.val • y - (g.1 + g.2.val • q.1)) < g.2.val * q.2.val) = _
  simp only [add_sub_add_left_eq_sub,← smul_sub,Stress.Geometry.radius_smul g.2.property.le,
    mul_lt_mul_iff_right₀ g.2.property,hit]

theorem ball_packet (g q : Sphere) (B : Spacing) (n : ℕ) :
    Book.sphere B (ball g q) n = ball g (Book.sphere B q n) :=
  Prod.ext rfl (Subtype.ext (mul_assoc g.2.val q.2.val (B.val ^ n)))

theorem place_place (g q : Sphere) (x : Leg) : placeLeg g (placeLeg q x) = placeLeg (ball g q) x := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext (mul_assoc g.2.val q.2.val x.2.1.val).symm) rfl)
  change g.1 + g.2.val • (q.1 + q.2.val • x.1) = g.1 + g.2.val • q.1 + (g.2.val*q.2.val) • x.1
  rw [smul_add,smul_smul,add_assoc]

omit [Algebra ℝ J] in
theorem compose (g q : Sphere) (x : Space J) :
    affine J g (affine J q x) = affine J (ball g q) x := by
  refine Network.Flow.Mark.token_ext (U := (affine J g).comp (affine J q))
    (V := affine J (ball g q)) ?_ x
  intro i
  simp only [AlgHom.comp_apply,Network.Flow.Mark.affine_token,place_place]

variable {κ : Type} (b : Book κ) (J) (g q : Sphere) (i : κ)

theorem front : affine J g (b.front J q i) = b.front J (ball g q) i := by
  rw [← Book.affine_front b J q,compose,Book.affine_front]

theorem rear : affine J g (b.rear J q i) = b.rear J (ball g q) i := by
  rw [← Book.affine_rear b J q,compose,Book.affine_rear]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine
end
