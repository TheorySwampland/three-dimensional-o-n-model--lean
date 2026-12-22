module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith

/-! Convergence of the repeated covariance update in the operator
norm. The estimate only uses the derivative of the exponential at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open Filter NormedSpace
open scoped Topology

variable {E : Type} [NormedRing E] [NormOneClass E]

omit [NormOneClass E] in
theorem power_error (A B : E) {u K : ℝ} (hu : 1 ≤ u) (hA : ‖A‖ ≤ u)
    {n : ℕ} (hb : ∀ j ≤ n, ‖B^j‖ ≤ K) : ‖A^n-B^n‖ ≤ u^n * (n * ‖A-B‖) * K := by
  have hk := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hp := zero_le_one.trans hu
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih fun j hj => hb j (by omega)
    rw [pow_succ',pow_succ',show A*A^n - B*B^n = A*(A^n-B^n) + (A-B)*B^n by
      rw [mul_sub,sub_mul]; abel]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hA hi (norm_nonneg _) hp))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb n (by omega)) (norm_nonneg _)))).trans ?_)
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n+1) hu)
      (mul_nonneg (norm_nonneg (A-B)) hk)
    rw [Nat.cast_succ,pow_succ]
    rw [pow_succ] at hh
    linarith only [hh]

variable [NormedAlgebra ℝ E] [CompleteSpace E]

omit [NormOneClass E] in
theorem tangent (A : E) :
    Tendsto (fun n : ℕ => n * ‖1 + (n:ℝ)⁻¹ • A - exp ((n:ℝ)⁻¹ • A)‖)
      atTop (𝓝 0) := by
  have h : HasDerivAt (fun t : ℝ => 1 + t • A - exp (t • A)) 0 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1).sub
      (hasDerivAt_exp_smul_const A (0:ℝ))
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE _)
  simpa only [Function.comp_def,inv_inv,zero_add,zero_smul,add_zero,exp_zero,sub_self,sub_zero,
    norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_zero] using
    ((hasDerivAt_iff_tendsto_slope_zero.mp h).comp ht).norm

theorem euler [NormedAlgebra ℚ E] (A : E) :
    Tendsto (fun n : ℕ => (1 + (n:ℝ)⁻¹ • A)^n) atTop (𝓝 (exp A)) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((exp_continuous.comp (continuous_id.smul (continuous_const (y := A)))).continuousOn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((Real.tendsto_one_add_div_pow_exp ‖A‖).mul (tangent A)).mul_const K
  rw [mul_zero,zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  have he (j : ℕ) : exp ((n:ℝ)⁻¹ • A) ^ j = exp ((j / (n:ℝ)) • A) := by
    rw [← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_eq_mul_inv]
  have hb : ∀ j ≤ n, ‖exp ((n:ℝ)⁻¹ • A) ^ j‖ ≤ K := by
    intro j hj
    rw [he]
    exact hK _ ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hj)⟩
  have hu : ‖1 + (n:ℝ)⁻¹ • A‖ ≤ 1 + ‖A‖ / n := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  have hu' : 1 ≤ 1 + ‖A‖ / n := le_add_of_nonneg_right (by positivity)
  have h := power_error _ _ hu' hu hb
  rw [he,div_self hp.ne',one_smul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
