module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Skew operators whose square is minus an orthogonal projection, and the
real rotations which they generate. They describe one or several orthogonal
planes turned together, continuity/smooth-charge.md, lines 68–81. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open scoped InnerProductSpace
open PhaseDiagram (rotateSpin)

/-- A skew operator which is a complex structure on its range. -/
structure Turn (N : ℕ+) where
  op : SpinSpace N →L[ℝ] SpinSpace N
  skew : ∀ x y, ⟪op x, y⟫_ℝ = -⟪x, op y⟫_ℝ
  cube : ∀ x, op (op (op x)) = -op x

namespace Turn

variable {N : ℕ+} (T : Turn N)

theorem inner_op_self (x : SpinSpace N) : ⟪x, T.op x⟫_ℝ = 0 := by
  have h := T.skew x x
  rw [real_inner_comm] at h
  linarith only [h]

theorem inner_op_op (x y : SpinSpace N) : ⟪T.op x, T.op y⟫_ℝ = -⟪x, T.op (T.op y)⟫_ℝ := T.skew _ _

theorem inner_op_square (x y : SpinSpace N) :
    ⟪T.op x, T.op (T.op y)⟫_ℝ = ⟪x, T.op y⟫_ℝ := by
  rw [T.skew, T.cube, inner_neg_right, neg_neg]

theorem inner_square_op (x y : SpinSpace N) :
    ⟪T.op (T.op x), T.op y⟫_ℝ = -⟪x, T.op y⟫_ℝ := by
  rw [T.skew, inner_op_square]

theorem inner_square_square (x y : SpinSpace N) :
    ⟪T.op (T.op x), T.op (T.op y)⟫_ℝ = ⟪T.op x, T.op y⟫_ℝ := by
  rw [T.inner_square_op, T.inner_op_op]

/-- The rotation by an angle in every plane of the range. -/
def rotate (t : ℝ) (x : SpinSpace N) : SpinSpace N :=
  x + (1 - Real.cos t) • T.op (T.op x) + Real.sin t • T.op x

theorem rotate_add (s t : ℝ) (x : SpinSpace N) :
    T.rotate s (T.rotate t x) = T.rotate (s + t) x := by
  simp only [rotate, map_add, map_smul, T.cube, map_neg, Real.cos_add, Real.sin_add]
  module

theorem rotate_zero (x : SpinSpace N) : T.rotate 0 x = x := by
  simp [rotate]

theorem inner_rotate_right (t : ℝ) (x y : SpinSpace N) :
    ⟪x, T.rotate t y⟫_ℝ = ⟪x, y⟫_ℝ - (1 - Real.cos t) * ⟪T.op x, T.op y⟫_ℝ +
      Real.sin t * ⟪x, T.op y⟫_ℝ := by
  rw [rotate, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, T.inner_op_op]
  ring

theorem inner_rotate_left (t : ℝ) (x y : SpinSpace N) :
    ⟪T.rotate t x, y⟫_ℝ = ⟪x, T.rotate (-t) y⟫_ℝ := by
  have h : ⟪y, T.op x⟫_ℝ = -⟪x, T.op y⟫_ℝ := by rw [real_inner_comm, T.skew]
  rw [real_inner_comm, inner_rotate_right, inner_rotate_right, Real.cos_neg, Real.sin_neg,
    real_inner_comm x y, real_inner_comm (T.op x) (T.op y), h]
  ring

theorem inner_rotate_rotate (s t : ℝ) (x y : SpinSpace N) :
    ⟪T.rotate s x, T.rotate t y⟫_ℝ = ⟪x, T.rotate (t - s) y⟫_ℝ := by
  rw [inner_rotate_left, rotate_add]
  congr 2
  ring

/-- The rotation as an isometry. -/
def rotation (t : ℝ) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N where
  toFun := T.rotate t
  invFun := T.rotate (-t)
  map_add' x y := by
    simp only [rotate, map_add]
    module
  map_smul' c x := by
    simp only [rotate, map_smul, RingHom.id_apply]
    module
  left_inv x := by rw [T.rotate_add, neg_add_cancel, T.rotate_zero]
  right_inv x := by rw [T.rotate_add, add_neg_cancel, T.rotate_zero]
  norm_map' x := by
    change ‖T.rotate t x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_rotate_rotate, sub_self, rotate_zero]

theorem rotation_apply (t : ℝ) (x : SpinSpace N) : T.rotation t x = T.rotate t x := rfl

theorem rotation_symm_apply (t : ℝ) (x : SpinSpace N) :
    (T.rotation t).symm x = T.rotate (-t) x := rfl

/-- The product of two unit vectors when the second is turned by an imaginary
angle, extended to complex angles. -/
def link (t : ℂ) (x y : SpinSpace N) : ℂ :=
  (⟪x, y⟫_ℝ : ℂ) + (Complex.cosh t - 1) * (⟪T.op x, T.op y⟫_ℝ : ℂ) -
    Complex.I * Complex.sinh t * (⟪x, T.op y⟫_ℝ : ℂ)

theorem link_zero (x y : SpinSpace N) : T.link 0 x y = (⟪x, y⟫_ℝ : ℂ) := by
  simp [link]

/-- At an imaginary parameter the link is a real rotation. -/
theorem link_mul_I (t : ℝ) (x y : SpinSpace N) :
    T.link (t * Complex.I) x y = (⟪x, T.rotate t y⟫_ℝ : ℂ) := by
  rw [link, inner_rotate_right, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  linear_combination (-Complex.sin t * (⟪x, T.op y⟫_ℝ : ℂ)) * Complex.I_mul_I

end Turn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
