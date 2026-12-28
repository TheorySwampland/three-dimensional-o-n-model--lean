module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Orthogonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Reference

/-! The forty-eight spatial symmetries of the cube with the same
composition law as the signed permutations of lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

open Stress Stress.Fixed QFTInfra.Foundation
open Stress.Fixed.Gap.Tower (Motion)

/-- The group law acts by pulls along the coordinate permutation.
The sign attached to an output coordinate is applied last. -/
def Element := Motion

def data : Element ≃ Motion := Equiv.refl _

instance : Fintype Element := inferInstanceAs (Fintype Motion)
instance : DecidableEq Element := inferInstanceAs (DecidableEq Motion)

theorem card : Fintype.card Element = 48 := by
  rw [Fintype.card_congr data]
  simp [Motion, Fintype.card_perm, Nat.factorial]

theorem product_assoc (g h k : Motion) :
    (g.product h).product k = g.product (h.product k) := by
  apply Prod.ext
  · exact (mul_assoc _ _ _).symm
  funext i
  cases hg : g.2 i <;> cases hh : h.2 (g.1 i) <;> simp [Motion.product, hg, hh]

theorem product_one (g : Motion) : g.product Motion.identity = g := by
  refine Prod.ext (one_mul _) ?_
  funext i
  cases h : g.2 i <;> simp [Motion.identity, Motion.product, h]

theorem product_inverse (g : Motion) : g.inverse.product g = Motion.identity := by
  refine Prod.ext (mul_inv_cancel _) ?_
  funext i
  cases h : g.2 (g.1.symm i) <;> simp [Motion.inverse, Motion.identity, Motion.product, h]

instance : Group Element where
  mul := Motion.product
  one := Motion.identity
  inv := Motion.inverse
  mul_assoc := product_assoc
  one_mul g := (show Motion.identity.product (data g) = data g from
    Prod.ext (mul_one _) rfl)
  mul_one := product_one
  inv_mul_cancel := product_inverse

def matrix (g : Element) : Tensor := cubeMatrix (data g).1 (data g).2

theorem orthogonal (g : Element) : (matrix g).transpose * matrix g = 1 :=
  Construction.Mesh.Chain.cube_ortho _ _

theorem matrix_apply (g : Element) (x : Point 2) (i : Fin 3) :
    (matrix g).mulVec x i = (direction ((data g).2 i) : ℝ) * x ((data g).1 i) :=
  Construction.Mirror.cube_mulVec _ _ _ _

theorem matrix_one : matrix 1 = 1 := by
  change cubeMatrix (Equiv.refl _) (fun _ => true) = 1
  ext i j
  simp [cubeMatrix, Matrix.one_apply, direction]

theorem matrix_mul (g h : Element) : matrix (g * h) = matrix g * matrix h := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← Matrix.mulVec_mulVec]
  funext i
  rw [matrix_apply, matrix_apply, matrix_apply,
    show data (g * h) = (data g).product (data h) from rfl]
  cases hg : (data g).2 i <;> cases hh : (data h).2 ((data g).1 i) <;>
    simp [Motion.product, hg, hh, direction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube
end
