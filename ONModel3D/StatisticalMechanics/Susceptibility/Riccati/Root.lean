module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Regularized square roots of the same-sign charge defect, as in
response/scale.md (4) and disorder/thermal.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati

open Set

/-- Regularization is performed after the charge scaling by t². -/
def regular (D : ℝ → ℝ) (ε t : ℝ) := Real.sqrt (D t / t ^ 2 + ε)

variable {D : ℝ → ℝ} {ε t C : ℝ}

theorem regular_pos (hD : 0 ≤ D t) (hε : 0 < ε) : 0 < regular D ε t :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (div_nonneg hD (sq_nonneg _)) hε)

theorem root_le (hD : 0 ≤ D t) (hε : 0 ≤ ε) (ht : 0 < t) :
    Real.sqrt (D t) ≤ t * regular D ε t := by
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε : D t / t ^ 2 ≤ D t / t ^ 2 + ε)
  rw [Real.sqrt_div hD, Real.sqrt_sq ht.le] at h
  rw [mul_comm, ← div_le_iff₀ ht]
  exact h

theorem regular_deriv (hd : DifferentiableAt ℝ D t) (hD : 0 ≤ D t)
    (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (regular D ε)
      (((deriv D t - 2 / t * D t) / t ^ 2) / (2 * regular D ε t)) t := by
  have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2*t) t := by
    exact ((hasDerivAt_id' t).pow 2).congr_deriv (by norm_num)
  have hh : HasDerivAt (fun s => D s / s ^ 2)
      ((deriv D t - 2 / t * D t) / t ^ 2) t := by
    refine (hd.hasDerivAt.fun_div hs (pow_ne_zero _ ht.ne')).congr_deriv ?_
    field_simp
  exact (hh.add_const ε).sqrt
    (add_pos_of_nonneg_of_pos (div_nonneg hD (sq_nonneg _)) hε).ne'

/-- Only the lower side of the triangular derivative bound is needed for
comparison back towards the zero-field endpoint. -/
theorem regular_lower (hd : DifferentiableAt ℝ D t) (hD : 0 ≤ D t)
    (hε : 0 < ε) (ht : 0 < t) (hC : 0 ≤ C)
    (hb : |deriv D t - 2 / t * D t| ≤ 2 * Real.sqrt (D t) * C) :
    -(C / t) ≤ deriv (regular D ε) t := by
  have hp := regular_pos hD hε
  rw [(regular_deriv hd hD hε ht).deriv, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine le_trans ?_ (abs_le.mp hb).1
  have h := mul_le_mul_of_nonneg_right (root_le hD hε.le ht) hC
  have he : -(C / t) * (2 * regular D ε t) * t ^ 2 = -2 * (t * regular D ε t * C) := by
    field_simp
  rw [he]
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati
end
