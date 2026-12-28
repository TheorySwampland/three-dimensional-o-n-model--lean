module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Tensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unnormalized conditional moment and its denominator are
multilinear in the inserted directions. Each row has norm at most
one in supremum norms, uniformly over the finite alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open Finset PowerSeries UniqueCFT.Report
open scoped Classical

variable {Ω : Type} [Fintype Ω] (q : Law Ω)

def raw (n : ℕ) : (Ω → ℝ) [×n]→L[ℝ] TestDual Ω :=
  ∑ x : Ω, (q.mass x / n.factorial) • (power n x).smulRight (evaluation x)

theorem raw_apply (n : ℕ) (L X : Ω → ℝ) :
    raw q n (fun _ => L) X = coeff n (Taylor.series q L X) := by
  rw [raw,_root_.sum_apply,_root_.sum_apply,Taylor.series_coeff,Law.mean]
  refine sum_congr rfl fun x _ => ?_
  rw [_root_.smul_apply,ContinuousMultilinearMap.smulRight_apply,
    _root_.smul_apply,power_apply]
  change q.mass x / n.factorial * (L x ^ n * X x) = _
  ring

theorem raw_norm (n : ℕ) : ‖raw q n‖ ≤ 1 := by
  let F (x : Ω) := (q.mass x / n.factorial) • (power n x).smulRight (evaluation x)
  have hsum : ‖∑ x, F x‖ ≤ ∑ x, ‖F x‖ := norm_sum_le univ F
  refine hsum.trans ((sum_le_sum ?_).trans_eq q.total)
  intro x _
  have hp := q.positive x
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold F
  refine le_trans (ContinuousMultilinearMap.opNorm_smul_le _ _) ?_
  rw [Real.norm_of_nonneg (by positivity),ContinuousMultilinearMap.norm_smulRight]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (div_le_self hp.le hf)
  exact (mul_le_of_le_one_left (norm_nonneg _) (power_norm _ _)).trans (evaluation_norm _)

def normalizer (n : ℕ) : (Ω → ℝ) [×n]→L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : Ω → ℝ)).compContinuousMultilinearMap (raw q n)

theorem normalizer_apply (n : ℕ) (L : Ω → ℝ) :
    normalizer q n (fun _ => L) = coeff n (Taylor.partition q L) :=
  raw_apply q n L 1

theorem normalizer_norm (n : ℕ) : ‖normalizer q n‖ ≤ 1 := by
  have ht : ‖ContinuousLinearMap.apply ℝ ℝ (1 : Ω → ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp))
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (raw_norm q n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
