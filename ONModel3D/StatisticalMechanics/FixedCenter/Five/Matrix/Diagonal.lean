module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Diagonal bounds for a transport derivative symmetrized by the cost Hessian. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℝ} {L : Matrix ι ι ℝ}

theorem det_pos (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) : 0 < L.det := by
  have h := hL.det_pos
  rw [det_mul] at h
  exact pos_of_mul_pos_right h (PosDef.diagonal ha).det_pos.le

theorem diag_pos (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) (i : ι) :
    0 < L i i := by
  have h := hL.diag_pos (i := i)
  rw [diagonal_mul] at h
  exact pos_of_mul_pos_right h (ha i).le

/-- Cauchy–Schwarz for the basis vector and its inverse image under the transport derivative. -/
theorem one_le_diag_mul_inv (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) (i : ι) :
    1 ≤ L i i * L⁻¹ i i := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr (det_pos ha hL).ne'
  have h := hL.star_dotProduct_mulVec_mul_le (Pi.single i 1) (L⁻¹ *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
    diagonal_mulVec_single] at h
  simp [mulVec_single, diagonal_mul] at h
  apply le_of_mul_le_mul_left _ (mul_pos (ha i) (ha i))
  linarith

theorem two_le_diag_add_inv (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) (i : ι) :
    2 ≤ L i i + L⁻¹ i i := by
  apply le_of_mul_le_mul_left _ (diag_pos ha hL i)
  linarith [sq_nonneg (L i i - 1), one_le_diag_mul_inv ha hL i]

/-- The one-sided difference needed on the large-ratio exceptional set. -/
theorem sq_posPart_le_diag_add_inv_sub_two
    (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) (i : ι) :
    max (1 - L i i) 0 ^ 2 ≤ L i i + L⁻¹ i i - 2 := by
  rcases le_total 1 (L i i) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [two_le_diag_add_inv ha hL i]
  rw [max_eq_left (sub_nonneg.mpr h)]
  apply le_of_mul_le_mul_left _ (diag_pos ha hL i)
  linarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1 - L i i)), one_le_diag_mul_inv ha hL i]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
