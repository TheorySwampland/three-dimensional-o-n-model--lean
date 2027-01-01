module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

/-! Operator exponential for an imaginary rotation on a pair of real
vectors. The product uses its maximum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open NormedSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def evolution (J : W →L[ℝ] W) (v : W) (t : ℝ) := exp (t • J) v

omit [CompleteSpace W] in
theorem evolution_zero (J : W →L[ℝ] W) (v : W) : evolution J v 0 = v := by
  rw [evolution,zero_smul,exp_zero,one_apply_eq_self]

theorem evolution_deriv (J : W →L[ℝ] W) (v : W) (t : ℝ) :
    HasDerivAt (evolution J v) (J (evolution J v t)) t := by
  have h := (hasDerivAt_exp_smul_const' J t).clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero] at h
  exact h

private theorem majorant [Nontrivial W] (J : W →L[ℝ] W) : ‖exp J‖ ≤ Real.exp ‖J‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) J).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖J‖) fun n => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le J n) (by positivity)

theorem evolution_norm (J : W →L[ℝ] W) {s : ℝ} (h : ‖J‖ ≤ s) (v : W) (t : ℝ) :
    ‖evolution J v t‖ ≤ Real.exp (s*|t|) * ‖v‖ := by
  rcases subsingleton_or_nontrivial W with h₀|h₀
  · rw [Subsingleton.elim (evolution J v t) 0,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  apply ((exp (t • J)).le_opNorm v).trans
  refine mul_le_mul_of_nonneg_right ((majorant _).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg v)
  rw [norm_smul,Real.norm_eq_abs,mul_comm s]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def block (J : W →L[ℝ] W) : W × W →L[ℝ] W × W :=
  (-J.comp (ContinuousLinearMap.snd ℝ W W)).prod (J.comp (ContinuousLinearMap.fst ℝ W W))

omit [CompleteSpace W] in
theorem block_norm (J : W →L[ℝ] W) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ v, ‖J v‖ ≤ s * ‖v‖) : ‖block J‖ ≤ s := by
  apply ContinuousLinearMap.opNorm_le_bound _ hs
  intro v
  change ‖(-J v.2,J v.1)‖ ≤ _
  rw [Prod.norm_mk,norm_neg]
  exact max_le ((h _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) hs))
    ((h _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
