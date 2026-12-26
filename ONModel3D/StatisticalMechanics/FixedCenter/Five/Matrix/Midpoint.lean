module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Diagonal
import Mathlib.Tactic

/-! Passing from the midpoint parametrization to the transport derivative. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : ι → ℝ} {X Y : Matrix ι ι ℝ}

/-- Two symmetrized endpoint Jacobians with average identity give a
positive definite symmetrized derivative from the first endpoint to the second. -/
theorem midpoint_posDef (ha : ∀ i, 0 < a i)
    (hx : (diagonal a * X).PosSemidef) (hy : (diagonal a * Y).PosSemidef)
    (hxy : X + Y = (2 : ℝ) • (1 : Matrix ι ι ℝ))
    (hx' : IsUnit X.det) (hy' : IsUnit Y.det) : (diagonal a * (Y * X⁻¹)).PosDef := by
  have hd := (PosDef.diagonal ha).det_pos.ne'
  have hX := hx.posDef_iff_det_ne_zero.mpr (by rw [det_mul]; exact mul_ne_zero hd hx'.ne_zero)
  have hY := hy.posDef_iff_det_ne_zero.mpr (by rw [det_mul]; exact mul_ne_zero hd hy'.ne_zero)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr hx'
  have hv := (Matrix.isUnit_iff_isUnit_det _).mpr hy'
  have hc : X * Y = Y * X := by
    have h : Y = (2 : ℝ) • (1 : Matrix ι ι ℝ) - X := eq_sub_of_add_eq' hxy
    rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hs : Xᴴ * (diagonal a * Y) = Yᴴ * (diagonal a * X) := by
    have h₁ := hx.isHermitian.eq
    have h₂ := hy.isHermitian.eq
    rw [conjTranspose_mul, diagonal_conjTranspose, star_trivial] at h₁ h₂
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, h₂, Matrix.mul_assoc, Matrix.mul_assoc, hc]
  have hsum := ((Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hY).add
    ((Matrix.IsUnit.posDef_star_left_conjugate_iff hv).mpr hX)
  rw [star_eq_conjTranspose, star_eq_conjTranspose, ← hs, ← Matrix.mul_add,
    hxy, Matrix.mul_smul, Matrix.mul_one] at hsum
  have h := hsum.smul (show 0 < (1 / 2 : ℝ) by norm_num)
  rw [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at h
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mp
  rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul _ hx', Matrix.mul_one]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
