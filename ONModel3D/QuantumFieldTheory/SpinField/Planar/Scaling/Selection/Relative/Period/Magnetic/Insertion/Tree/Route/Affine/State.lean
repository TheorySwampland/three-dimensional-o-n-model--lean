module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Motion

/-! Only the closed component carries a density factor. The open word is transported by the algebra homomorphism. -/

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

def weight (J : Type) [CommRing J] [Algebra ℝ J] (g : Sphere) : J :=
  algebraMap ℝ J (g.2.val^3)

structure Tracks (g : Sphere) (z' z : Branch (Space J) Sphere) : Prop where
  base : z'.base = affine J g z.base
  missing : z'.missing = affine J g z.missing
  closed : weight J g • z'.closed = affine J g z.closed

theorem Tracks.leaf (g : Sphere) (x : Space J) : Tracks g (Branch.leaf (affine J g x)) (Branch.leaf x) :=
  ⟨rfl,(map_zero (affine J g)).symm,(smul_zero (weight J g)).trans (map_zero (affine J g)).symm⟩

theorem Tracks.one (g : Sphere) : Tracks g (1 : Branch (Space J) Sphere) 1 :=
  ⟨(map_one (affine J g)).symm,(map_zero (affine J g)).symm,(smul_zero (weight J g)).trans (map_zero (affine J g)).symm⟩

theorem Tracks.mul (hz : Tracks g z' z) (hw : Tracks g w' w) :
    Tracks g (z'*w') (z*w) := by
  constructor
  · change z'.base * w'.base = affine J g (z.base * w.base)
    rw [hz.base,hw.base,map_mul]
  · change z'.missing*w'.base + z'.base*w'.missing = affine J g (z.missing*w.base + z.base*w.missing)
    rw [hz.missing,hw.base,hz.base,hw.missing,map_add,map_mul,map_mul]
  change weight J g • (z'.closed*w'.base + z'.base*w'.closed) =
    affine J g (z.closed*w.base + z.base*w.closed)
  rw [smul_add,← smul_mul_assoc,← mul_smul_comm,hz.closed,hw.base,hz.base,hw.closed,map_add,map_mul,map_mul]

theorem Tracks.openPart (hz : Tracks g z' z) : z'.openPart = affine J g z.openPart := by
  rw [Branch.openPart,Branch.openPart,hz.base,hz.missing,map_sub]

theorem Tracks.root {V : Space J →ₗ[J] J} {H : Point 2 → Space J →ₗ[J] J}
    (hz : Tracks g z' z) (hv : Similar V) (hh : Covariant H) (y : Point 2) :
    (g.2.val^3) • (Template.read V (H (point g y))).root z' =
      (Template.read V (H y)).root z := by
  change (g.2.val^3) • (H (point g y) z'.openPart + V z'.closed) = H y z.openPart + V z.closed
  rw [smul_add,hz.openPart,hh]
  change H y z.openPart + (g.2.val^3) • V z'.closed = _
  rw [Algebra.smul_def]
  change H y z.openPart + weight J g • V z'.closed = _
  rw [← map_smul,hz.closed,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine
end
