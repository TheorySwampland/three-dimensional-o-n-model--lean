module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Operator

/-! # Addition, reflection and the transfer projection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

namespace Modes

variable (D : Modes K C R) (π : Rep K H)

theorem transfer_add (z t x y u v w : ℂ) :
    D.transfer π z (t+u) (x+v) (y+w) =
      D.transfer π z t x y * D.transfer π z u v w := by
  rw [transfer, transfer, transfer, ← map_mul]
  apply congrArg π
  apply ContinuousMap.ext
  intro k
  simp only [symbol, ContinuousMap.coe_mk, ContinuousMap.mul_apply, multiplier, ← Complex.exp_add]
  congr 1
  unfold time space
  ring

theorem transfer_square (z t x y : ℂ) :
    D.transfer π z (t/2) (x/2) (y/2) * D.transfer π z (t/2) (x/2) (y/2) =
      D.transfer π z t x y := by
  rw [← D.transfer_add, add_halves, add_halves, add_halves]

theorem transfer_zero (z : ℂ) : D.transfer π z 0 0 0 = π 1 := by
  rw [transfer]
  apply congrArg π
  ext u
  simp [symbol, multiplier, time, space]

theorem heat_zero : D.heat π 0 = π 1 := by
  rw [heat]
  apply congrArg π
  ext u
  simp [weight]

theorem heat_add (m n : ℕ) :
    D.heat π (m+n) = D.heat π m * D.heat π n := by
  rw [heat, heat, heat, ← map_mul]
  apply congrArg π
  apply ContinuousMap.ext
  intro u
  simp only [weight, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Nat.cast_add,
    add_mul, neg_add, Real.exp_add, Complex.ofReal_mul]

theorem heat_star (n : ℕ) : star (D.heat π n) = D.heat π n := by
  rw [heat, ← map_star]
  apply congrArg π
  apply ContinuousMap.ext
  intro u
  exact Complex.conj_ofReal (Real.exp (-(n*D.energy u)))

theorem transfer_star (z t x y : ℂ) :
    star (D.transfer π z t x y) =
      D.transfer π (-conj z) (conj t) (-conj x) (-conj y) := by
  rw [transfer, transfer, ← map_star]
  apply congrArg π
  apply ContinuousMap.ext
  intro u
  change conj (multiplier R z t x y (D.energy u) (D.px u) (D.py u)) =
    multiplier R (-conj z) (conj t) (-conj x) (-conj y) (D.energy u) (D.px u) (D.py u)
  simp only [multiplier, ← Complex.exp_conj, time, space, Complex.sin_neg, Complex.cos_neg,
    map_add, map_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.cos_conj, Complex.sin_conj]
  congr 1
  ring

theorem transfer_reflection (b t x y : ℝ) :
    star (D.transfer π (b * Complex.I) t x y) =
      D.transfer π (b * Complex.I) t (-x) (-y) := by
  rw [D.transfer_star]
  simp

theorem heat_mul_transfer (n : ℕ) (z t x y : ℂ) :
    D.heat π n * D.transfer π z t x y = D.transfer π z t x y * D.heat π n := by
  rw [heat, transfer, ← map_mul, ← map_mul, mul_comm]

theorem transfer_mul_transfer (z t x y z' t' x' y' : ℂ) :
    D.transfer π z t x y * D.transfer π z' t' x' y' =
      D.transfer π z' t' x' y' * D.transfer π z t x y := by
  rw [transfer, transfer, ← map_mul, ← map_mul, mul_comm]

end Modes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
