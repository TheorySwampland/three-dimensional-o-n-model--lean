module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Diagonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The supporting hyperplane of the log determinant and its monotonicity. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

private theorem log_det_le_trace_sub_card (hA : A.PosDef) :
    log A.det ≤ A.trace - Fintype.card ι := by
  have h (i : ι) : 0 < (hA.isHermitian.eigenvalues i : ℝ) := hA.eigenvalues_pos i
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (h i).ne')]
  simpa [Finset.sum_sub_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (h i))

/-- Apply the scalar tangent bound to a positive definite congruence. -/
theorem log_det_sub_le_trace (hA : A.PosDef) (hB : B.PosDef) :
    log A.det - log B.det ≤ trace (B⁻¹ * (A - B)) := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.inv.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hX
  have hd : (X * A * Xᴴ).det = B.det⁻¹ * A.det := by
    rw [← Ring.inverse_eq_inv, ← det_nonsing_inv, hX, det_mul, det_mul, det_mul]
    ring
  have hp : (X * A * Xᴴ).PosDef :=
    (hA.posSemidef.mul_mul_conjTranspose_same X).posDef_iff_det_ne_zero.mpr
      (hd.trans_ne (mul_ne_zero (inv_ne_zero hB.det_pos.ne') hA.det_pos.ne'))
  have h := log_det_le_trace_sub_card hp
  rw [hd, Real.log_mul (inv_ne_zero hB.det_pos.ne') hA.det_pos.ne', Real.log_inv,
    trace_mul_cycle, ← hX] at h
  rw [Matrix.mul_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
    trace_sub, trace_one]
  linarith

theorem trace_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ trace (A * B) := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hX, star_eq_conjTranspose, ← trace_mul_cycle]
  exact (hB.mul_mul_conjTranspose_same X).trace_nonneg

theorem det_mono (hA : A.PosSemidef) (hB : B.PosDef) (h : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  rcases eq_or_ne A.det 0 with h0 | h0
  · exact h0.le.trans hB.det_pos.le
  have hA' := hA.posDef_iff_det_ne_zero.mpr h0
  apply (Real.log_le_log_iff hA'.det_pos hB.det_pos).mp
  have htr := trace_mul_nonneg hB.inv.posSemidef h
  rw [← neg_sub, Matrix.mul_neg, trace_neg] at htr
  linarith [log_det_sub_le_trace hA' hB]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
