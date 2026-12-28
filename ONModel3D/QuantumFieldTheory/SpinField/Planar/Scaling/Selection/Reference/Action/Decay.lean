module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

/-! The same centered posterior contraction controls ordinary test coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Filter Meet.Coupling
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ} {u f : E →L[ℝ] ℝ} {e : E}
    {T : E →ₗ[ℝ] E}

/-- Only centered signed functionals are contracted. The ordinary test
operator may have a nondecaying constant mode. -/
theorem decay (hc : ‖C.comp (remove (ContinuousLinearMap.apply ℝ ℝ e) u)‖ < 1)
    (ht : ∀ d x, C d x = d (T x)) (he : T e = e) (hf : f e = 0) (x : E) :
    Tendsto (fun n : ℕ => f (T^[n] x)) atTop (𝓝 0) := by
  let M := C.comp (remove (ContinuousLinearMap.apply ℝ ℝ e) u)
  have hp (n : ℕ) (y : E) : (M^[n] f) y = f (T^[n] y) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      have h₀ : (M^[n] f) e = 0 := by rw [ih,Function.iterate_fixed he,hf]
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
      change C (remove _ _ _) y = _
      rw [remove_eq (m := ContinuousLinearMap.apply ℝ ℝ e) h₀,ht,ih]
  have hn (n : ℕ) : ‖M^[n] f‖ ≤ ‖M‖^n * ‖f‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg M) hc).mul_const ‖f‖).mul_const ‖x‖
  rw [zero_mul,zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [← hp]
  exact ((M^[n] f).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hn n) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
