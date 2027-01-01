module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical

/-! Only the base, missing part and closed term are needed for a root reading. A common factor is preserved by adjoining branches, even when the moment functional itself does not preserve products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine

open Finset
open Network.Flow (Item Family Sphere Within Legal Free)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old nodes mem_nodes parent nested smaller)
open Network.Flow.Room (Ratio)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {w : Family}

open Network.Flow.Mark (Book Leg Space token)
open QFTInfra.Foundation (Point)
variable {J : Type} [CommRing J] {α : Space J →ₐ[J] Space J}
    {c e : J} {x y u v : Space J} {z z' r r' : Branch (Space J) Sphere}

def Factor (α : Space J →ₐ[J] Space J) (c : J) (x y : Space J) : Prop :=
  α x = c • α y

theorem Factor.add (h : Factor α c x y) (g : Factor α c u v) :
    Factor α c (x+u) (y+v) := by unfold Factor at *; rw [map_add,map_add,h,g,smul_add]

theorem Factor.sub (h : Factor α c x y) (g : Factor α c u v) :
    Factor α c (x-u) (y-v) := by unfold Factor at *; rw [map_sub,map_sub,h,g,smul_sub]

theorem Factor.neg (h : Factor α c x y) : Factor α c (-x) (-y) := by
  unfold Factor at *
  rw [map_neg,map_neg,h,smul_neg]

theorem Factor.mul (h : Factor α c x y) (g : Factor α e u v) :
    Factor α (c*e) (x*u) (y*v) := by unfold Factor at *; rw [map_mul,map_mul,h,g,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem Factor.read (h : Factor α c x y) {V : Space J →ₗ[J] J} (hV : ∀ z, V (α z) = V z) :
    V x = c * V y := by
  calc
    V x = V (α x) := (hV x).symm
    _ = c * V y := by unfold Factor at h; rw [h,map_smul,hV,smul_eq_mul]

structure Scaled (α : Space J →ₐ[J] Space J) (c : J)
    (x y : Branch (Space J) Sphere) : Prop where
  base : Factor α c x.base y.base
  missing : Factor α c x.missing y.missing
  closed : Factor α c x.closed y.closed

theorem Scaled.leaf (h : Factor α c x y) : Scaled α c (Branch.leaf x) (Branch.leaf y) := by
  have hz : Factor α c 0 0 := by rw [Factor,map_zero,smul_zero]
  exact ⟨h,hz,hz⟩

theorem Scaled.one (α : Space J →ₐ[J] Space J) : Scaled α 1 1 1 :=
  Scaled.leaf (by rw [Factor,one_smul])

theorem Scaled.mul (h : Scaled α c z z') (g : Scaled α e r r') :
    Scaled α (c*e) (z*r) (z'*r') :=
  ⟨h.base.mul g.base,(h.missing.mul g.base).add (h.base.mul g.missing),
    (h.closed.mul g.base).add (h.base.mul g.closed)⟩

theorem Scaled.openPart (h : Scaled α c z z') : Factor α c z.openPart z'.openPart :=
  h.base.sub h.missing

theorem Scaled.root (h : Scaled α c z z') {V H : Space J →ₗ[J] J}
    (hV : ∀ x, V (α x) = V x) (hH : ∀ x, H (α x) = H x) :
    (Template.read V H).root z = c * (Template.read V H).root z' := by
  change H z.openPart + V z.closed = c * (H z'.openPart + V z'.closed)
  rw [h.openPart.read hH,h.closed.read hV,mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine
end
