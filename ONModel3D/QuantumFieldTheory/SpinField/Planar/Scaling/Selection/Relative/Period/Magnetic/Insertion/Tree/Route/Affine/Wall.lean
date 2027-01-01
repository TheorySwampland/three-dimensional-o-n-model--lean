module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Linear

/-! Commuting the similarity through a wall uses invariance for the ordinary projection and the cubic density law for its interior response. -/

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

include hV in
theorem erase (g q : Sphere) (x : Space J) (W W' : Space J →ₗ[J] J) :
    (physical b V W' D D₁ (ball g q)).wall.erase (affine J g x) =
      affine J g ((physical b V W D D₁ q).wall.erase x) := by
  change affine J g x - (∑ i, (∑ j, Book.entry D i j * V (b.rear J (ball g q) j * affine J g x)) •
    b.front J (ball g q) i) = affine J g (x - (∑ i, (∑ j, Book.entry D i j * V (b.rear J q j * x)) •
      b.front J q i))
  rw [map_sub,map_sum]
  refine congrArg (affine J g x - ·) (sum_congr rfl fun i _ => ?_)
  rw [map_smul,front]
  refine congrArg (· • b.front J (ball g q) i) (sum_congr rfl fun j _ => ?_)
  rw [← rear,← map_mul,hV]

include hH in
theorem inside (g q : Sphere) (y : Point 2) (x : Space J) (V : Space J →ₗ[J] J) :
    weight J g • (physical b V (H (point g y)) D D₁ (ball g q)).wall.inside (affine J g x) =
      affine J g ((physical b V (H y) D D₁ q).wall.inside x) := by
  change weight J g • (-(∑ i, (∑ j, Book.entry D i j *
    H (point g y) (b.rear J (ball g q) j * affine J g x)) • b.front J (ball g q) i)) =
      affine J g (-(∑ i, (∑ j, Book.entry D i j * H y (b.rear J q j * x)) • b.front J q i))
  rw [smul_neg,map_neg,map_sum,Finset.smul_sum]
  refine congrArg Neg.neg (sum_congr rfl fun i _ => ?_)
  rw [map_smul,front,smul_smul,mul_sum]
  refine congrArg (· • b.front J (ball g q) i) (sum_congr rfl fun j _ => ?_)
  rw [← rear,← map_mul,mul_left_comm,weight,← Algebra.smul_def,hH]

include hV hH

theorem pass (q : Sphere) (k : Bool) (hz : Tracks g z' z) (y : Point 2) :
    Tracks g ((physical b V (H (point g y)) D D₁ (ball g q)).wall.pass k (ball g q) z')
      ((physical b V (H y) D D₁ q).wall.pass k q z) := by
  let t := physical b V (H y) D D₁ q
  let t' := physical b V (H (point g y)) D D₁ (ball g q)
  have he : ∀ x, t'.wall.erase (affine J g x) = affine J g (t.wall.erase x) :=
    fun x => erase b D D₁ hV g q x _ _
  have hb : t'.wall.erase z'.base = affine J g (t.wall.erase z.base) := by rw [hz.base,he]
  have hc : weight J g • t'.wall.erase z'.closed = affine J g (t.wall.erase z.closed) := by
    rw [← Template.erase_smul,hz.closed,he]
  change Tracks g (t'.wall.pass k _ _) (t.wall.pass k _ _)
  cases k
  · refine ⟨hb,?_,?_⟩
    · simp only [Wall.pass,Wall.across,Wall.first,Bool.false_eq_true,ite_false,add_zero]
      rw [hz.missing,he]
    simp only [Wall.pass,Bool.false_eq_true,ite_false,add_zero]
    exact hc
  refine ⟨hb,?_,?_⟩
  · change z'.missing + (t'.wall.erase z'.base - z'.base) =
      affine J g (z.missing + (t.wall.erase z.base - z.base))
    rw [map_add,map_sub,hz.missing,hb,hz.base]
  change weight J g • (t'.wall.erase z'.closed + t'.wall.inside z'.openPart) =
    affine J g (t.wall.erase z.closed + t.wall.inside z.openPart)
  rw [smul_add,map_add,hc,hz.openPart]
  exact congrArg (_ + ·) (inside b D D₁ hH g q y _ V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine
end
