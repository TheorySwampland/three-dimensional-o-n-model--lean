module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color

/-! # Realizations for the two invariance laws

The spatial matrix acts on points by inverse coordinate lookup.
The spin isometry sends the input basis vector to the signed
output basis vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open Stress Scaling.Uniqueness.Rank.Radial Critical
open QFTInfra.Foundation

private def cube (u : Space) : Cube.Element :=
  Cube.data.symm ((u⁻¹).perm,fun i => !(u⁻¹).flip i)

def matrix (u : Space) : Matrix (Fin 3) (Fin 3) ℝ := Cube.matrix (cube u)

theorem matrix_orthogonal (u : Space) : (matrix u).transpose * matrix u = 1 :=
  Cube.orthogonal (cube u)

theorem matrix_point (u : Space) (x : Piece.Position) : (matrix u).mulVec x = point u x := by
  funext i
  rw [matrix,Cube.matrix_apply,cube,Cube.data.apply_symm_apply]
  change (direction (!(u⁻¹).flip i) : ℝ) * x ((u⁻¹).perm i) =
    (u⁻¹).pull Neg.neg x i
  cases h : (u⁻¹).flip i <;> simp [Signed.pull,Signed.twist,h,direction]

def spin (s : Spin) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  Color.action s.perm (fun i => !s.flip i)

theorem spin_component (s : Spin) (j : Fin 2) (f : RealTest) (x : Piece.Position) :
    spin s (componentTest (N:=2) j f x) =
      s.sign j • componentTest (N:=2) (s.perm j) f x := by
  have hs : Color.coeff (fun i => !s.flip i) j = s.sign j := by
    cases h : s.flip j <;> simp [Color.coeff,Signed.sign,h,direction]
  have hj : spin s (EuclideanSpace.single j (1 : ℝ)) =
      s.sign j • EuclideanSpace.single (s.perm j) (1 : ℝ) := by
    exact (Color.action_single s.perm (fun i => !s.flip i) j).trans
      (congrArg (· • EuclideanSpace.single (s.perm j) (1 : ℝ)) hs)
  have hm (a b : ℝ) (v : SpinSpace 2) : a • b • v = b • a • v := by
    rw [smul_smul,smul_smul,mul_comm]
  exact (map_smul (spin s) (f x) (EuclideanSpace.single j (1 : ℝ))).trans
    ((congrArg (f x • ·) hj).trans (hm (f x) (s.sign j) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
