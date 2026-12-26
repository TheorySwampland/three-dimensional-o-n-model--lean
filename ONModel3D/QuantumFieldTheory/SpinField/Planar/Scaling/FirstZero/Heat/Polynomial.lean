module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The unit Gaussian takes values in the compact interval [0,1].
Its power moments determine every continuous test of that variable,
with uniform approximation error controlled by the integral of |g|. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {g : Point 2 → ℝ}

private theorem weight_mem (x : Point 2) : weight 1 x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

theorem test_integrable (hg : Integrable g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => g x * f (weight 1 x)) := by
  have hw : Continuous (weight 1) := by
    unfold weight
    have := Collision.radius_continuous
    fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (0 : ℝ) 1))
  exact hg.mul_bdd (hf.comp hw).aestronglyMeasurable (.of_forall fun x => hC _ (weight_mem x))

private theorem polynomial_zero (hg : Integrable g)
    (hz : ∀ n : ℕ, (∫ x, g x * (weight 1 x) ^ n) = 0) (p : Polynomial ℝ) :
    (∫ x, g x * p.eval (weight 1 x)) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, mul_add]
    rw [integral_add (test_integrable hg p.continuous) (test_integrable hg q.continuous),
      hp, hq, zero_add]
  | monomial n c =>
    simp only [Polynomial.eval_monomial, mul_left_comm (g _) c]
    rw [integral_const_mul, hz n, mul_zero]

theorem test_zero (hg : Integrable g) (hz : ∀ n : ℕ, (∫ x, g x * (weight 1 x) ^ n) = 0)
    {f : ℝ → ℝ} (hf : Continuous f) : (∫ x, g x * f (weight 1 x)) = 0 := by
  have ht : Tendsto (fun ε : ℝ => (∫ x, ‖g x‖) * ε) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq, mul_zero] using h₀.const_mul (∫ x, ‖g x‖)
  refine norm_eq_zero.mp (le_antisymm (ge_of_tendsto ht ?_) (norm_nonneg _))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε hε
  have he : ‖∫ x, g x * p.eval (weight 1 x) - g x * f (weight 1 x)‖ ≤
      ∫ x, ‖g x‖ * ε := by
    refine norm_integral_le_of_norm_le (hg.norm.mul_const ε) (.of_forall fun x => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hp _ (weight_mem x)).le (norm_nonneg _)
  rw [integral_sub (test_integrable hg p.continuous) (test_integrable hg hf),
    polynomial_zero hg hz p, zero_sub, norm_neg, integral_mul_const] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
