module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Logarithm
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic.Positivity

/-! The logarithmic forward row belongs to the same division as
the posterior. Its last slot plays the role of the observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open UniqueCFT.Report Finset PowerSeries

variable {Ω : Type} [Fintype Ω] (q : Law Ω)

def cumulant : FormalMultilinearSeries ℝ (Ω → ℝ) ℝ
  | 0 => 0
  | n+1 => (n+1:ℝ)⁻¹ •
      (continuousMultilinearCurryRightEquiv' ℝ n (Ω → ℝ) ℝ).symm (row q n)

theorem cumulant_apply (n : ℕ) (v : Fin (n+1) → Ω → ℝ) :
    cumulant q (n+1) v = row q n (Fin.init v) (v (Fin.last n)) / (n+1:ℝ) := by
  rw [cumulant,_root_.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl

theorem cumulant_diagonal (n : ℕ) (L : Ω → ℝ) :
    cumulant q n (fun _ => L) = coeff n (Taylor.logarithm q L) := by
  cases n with
  | zero => rw [Taylor.log_zero]; rfl
  | succ n =>
    rw [cumulant_apply,Taylor.log_coeff]
    exact congrArg (· / (n+1:ℝ)) (row_apply q n L L)

theorem cumulant_norm (n : ℕ) : ‖cumulant q n‖ ≤ 3^n := by
  cases n with
  | zero => simp [cumulant]
  | succ n =>
    rw [cumulant]
    refine le_trans (ContinuousMultilinearMap.opNorm_smul_le _ _) ?_
    rw [LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (by positivity),pow_succ]
    have h : (n+1:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact (mul_le_of_le_one_left (norm_nonneg (row q n)) h).trans ((row_norm q n).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 3)))

theorem cumulant_first (L : Ω → ℝ) : cumulant q 1 (fun _ => L) = q.mean L := by
  rw [cumulant_diagonal,Taylor.log_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
