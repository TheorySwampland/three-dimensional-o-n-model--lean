module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Sign

/-! Translate all letters and multiply their coordinates and units by the same positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Speed.Depth.Radial.Magnetic.Word

variable {J : Type} [CommRing J]

def placeLeg (q : Sphere) (x : Leg) : Leg :=
  (q.1 + q.2.val • x.1,q.2*x.2.1,x.2.2)

def affine (J : Type) [CommRing J] (q : Sphere) : Space J →ₐ[J] Space J :=
  substitute (token J ∘ placeLeg q)

def Similar (L : Space J →ₗ[J] J) : Prop :=
  ∀ (q : Sphere) (y : Space J), L (affine J q y) = L y

theorem affine_single (q : Sphere) (w : Multiset Leg) (r : J) :
    affine J q (AddMonoidAlgebra.single w r) = AddMonoidAlgebra.single (w.map (placeLeg q)) r := by
  rw [affine,substitute_single,Cut.Free.product,AddMonoidAlgebra.smul_single',mul_one]

theorem affine_token (J : Type) [CommRing J] (q : Sphere) (u : Leg) :
    affine J q (token J u) = token J (placeLeg q u) := by
  rw [token,Cut.Free.token,affine_single,Multiset.map_singleton]
  rfl

theorem affine_product (J : Type) [CommRing J] (q : Sphere) (w : Family) :
    affine J q (word J w) = ∏ i, token J (placeLeg q (w.2 i).pin) := by
  simp only [word,map_prod,affine_token]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
