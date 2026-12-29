module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave

/-! The two matrix actions keep the spectator coordinate fixed.
Joint and marginal tests can therefore use the very same amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift

open UniqueCFT.Entropy Matrix
open scoped Kronecker

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def west (X : Matrix I I ℂ) (W : Matrix (I × J) K ℂ) : Matrix (I × J) K ℂ :=
  (X ⊗ₖ (1 : Matrix J J ℂ)) * W

def east (Y : Matrix J J ℂ) (W : Matrix (I × J) K ℂ) : Matrix (I × J) K ℂ :=
  ((1 : Matrix I I ℂ) ⊗ₖ Y) * W

theorem west_east (X : Matrix I I ℂ) (Y : Matrix J J ℂ) (W : Matrix (I × J) K ℂ) :
    west X (east Y W) = (X ⊗ₖ Y) * W := by
  rw [west,east,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

omit [DecidableEq I] [DecidableEq J] in
private theorem star_product (X X' : Matrix I I ℂ) (Y Y' : Matrix J J ℂ) :
    star (X ⊗ₖ Y) * (X' ⊗ₖ Y') = (star X * X') ⊗ₖ (star Y * Y') := by
  rw [mul_kronecker_mul]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.star_apply,kronecker_apply,star_mul,mul_comm]

variable [Fintype K] {ρ : Matrix (I × J) (I × J) ℝ} {W : Matrix (I × J) K ℝ}
local notation "w" => W.map Complex.ofReal

theorem linear_eq (hw : ρ = W * Wᵀ) (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    expect ρ (X ⊗ₖ Y) = pairing w (west X (east Y w)) := by
  rw [west_east]
  simpa only [star_one,Matrix.one_mul] using wave W hw 1 (X ⊗ₖ Y)

theorem joint_eq (hw : ρ = W * Wᵀ) (X : Matrix I I ℂ) (Y : Matrix J J ℂ)
    (X' : Matrix I I ℂ) (Y' : Matrix J J ℂ) :
    expect ρ ((star X * X') ⊗ₖ (star Y * Y')) =
      pairing (west X (east Y w)) (west X' (east Y' w)) := by
  rw [west_east,west_east,← star_product,wave W hw]

omit [DecidableEq I] in
theorem left_eq (hw : ρ = W * Wᵀ) (X X' : Matrix I I ℂ) :
    expect (traceRight ρ) (X * star X') =
      pairing (west (star X) w) (west (star X') w) := by
  have he := wave W hw (star X ⊗ₖ (1 : Matrix J J ℂ)) (star X' ⊗ₖ (1 : Matrix J J ℂ))
  rw [star_product,star_star,star_one,Matrix.one_mul] at he
  rw [left]
  exact he

omit [DecidableEq J] in
theorem right_eq (hw : ρ = W * Wᵀ) (Y Y' : Matrix J J ℂ) :
    expect (traceLeft ρ) (Y * star Y') =
      pairing (east (star Y) w) (east (star Y') w) := by
  have he := wave W hw ((1 : Matrix I I ℂ) ⊗ₖ star Y) ((1 : Matrix I I ℂ) ⊗ₖ star Y')
  rw [star_product,star_one,Matrix.one_mul,star_star] at he
  rw [right]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift
end
