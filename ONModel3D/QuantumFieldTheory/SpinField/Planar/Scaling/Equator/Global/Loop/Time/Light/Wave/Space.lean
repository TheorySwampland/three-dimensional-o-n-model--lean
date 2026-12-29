module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lattice
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The common plane amplitude is a vector with both its visible and
spectator coordinates retained. Each side acts on its own coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Matrix
open scoped Kronecker

abbrev Space (A K : Type*) := EuclideanSpace ℂ (A × K)

def embed {A K : Type*} (u : Matrix A K ℂ) : Space A K :=
  WithLp.toLp 2 fun p => u p.1 p.2

theorem inner_embed {A K : Type*} [Fintype A] [Fintype K] (u v : Matrix A K ℂ) :
    inner ℂ (embed u) (embed v) = Lift.pairing u v := by
  simp only [embed, PiLp.inner_apply, RCLike.inner_apply,
    Fintype.sum_prod_type, Lift.pairing, Matrix.trace, diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm, Complex.star_def]

variable {A I J K : Type*} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq A] [DecidableEq I] [DecidableEq J] [DecidableEq K]

def rows (K : Type*) [Fintype K] [DecidableEq K] (x : Matrix A A ℂ) :
    Space A K →L[ℂ] Space A K :=
  toEuclideanCLM (𝕜 := ℂ) (n := A × K) (x ⊗ₖ (1 : Matrix K K ℂ))

theorem rows_embed (x : Matrix A A ℂ) (u : Matrix A K ℂ) :
    rows K x (embed u) = embed (x * u) := by
  ext ⟨a,k⟩
  simp [rows, embed, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.mul_apply, ite_mul, mul_ite]

omit [Fintype A] [Fintype K] [DecidableEq A] [DecidableEq K] in
theorem star_tensor (x : Matrix A A ℂ) (y : Matrix K K ℂ) :
    star (x ⊗ₖ y) = star x ⊗ₖ star y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.star_apply, kronecker_apply, star_mul, mul_comm]

theorem star_rows (x : Matrix A A ℂ) :
    star (rows K x) = rows K (star x) := by
  rw [rows, ← map_star, star_tensor, star_one]
  rfl

def west (J K : Type*) [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (x : Matrix I I ℂ) : Space (I × J) K →L[ℂ] Space (I × J) K :=
  rows K (x ⊗ₖ (1 : Matrix J J ℂ))

def east (I K : Type*) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (y : Matrix J J ℂ) : Space (I × J) K →L[ℂ] Space (I × J) K :=
  rows K ((1 : Matrix I I ℂ) ⊗ₖ y)

theorem west_embed (x : Matrix I I ℂ) (u : Matrix (I × J) K ℂ) :
    west J K x (embed u) = embed (Lift.west x u) := rows_embed _ _

theorem east_embed (y : Matrix J J ℂ) (u : Matrix (I × J) K ℂ) :
    east I K y (embed u) = embed (Lift.east y u) := rows_embed _ _

theorem star_west (x : Matrix I I ℂ) :
    star (west J K x) = west J K (star x) := by
  rw [west, star_rows, star_tensor, star_one]
  rfl

theorem star_east (y : Matrix J J ℂ) :
    star (east I K y) = east I K (star y) := by
  rw [east, star_rows, star_tensor, star_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
