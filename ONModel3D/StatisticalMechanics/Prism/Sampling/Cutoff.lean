module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Transform
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A smooth cutoff with a nonvanishing real Laplace transform for the
point-support argument in ising-ii/prism/sampling.md, lines 32–37 and 95–99. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Filter
open scoped Topology ContDiff

theorem laplace_smul (h : ℝ → ℂ) (c z : ℂ) :
    laplace (fun t => c * h t) z = c * laplace h z := by
  rw [laplace, laplace, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem exists_cutoff :
    ∃ χ : ℝ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 0] 1 ∧
      tsupport χ ⊆ Set.Icc (-1) 1 ∧ ∀ x : ℝ, laplace χ x ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, half_pos one_pos, half_lt_self one_pos⟩
  let χ : ℝ → ℂ := fun t => b t
  have hsub : Function.support χ ⊆ Function.support b :=
    fun t ht => Complex.ofReal_ne_zero.mp ht
  refine ⟨χ, Complex.ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.mono hsub, ?_, ?_, ?_⟩
  · filter_upwards [b.eventuallyEq_one] with t ht
    change (b t : ℂ) = 1
    rw [ht, Pi.one_apply, Complex.ofReal_one]
  · intro t ht
    have ht' : t ∈ tsupport b := closure_mono hsub ht
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht'
    exact abs_le.mp ht'
  · intro x
    let F (t : ℝ) := Real.exp (x * t) * b t
    have hc : Continuous F := (continuous_const.mul continuous_id).rexp.mul b.continuous
    have hs : HasCompactSupport F := b.hasCompactSupport.mul_left
    have hp : 0 < ∫ t : ℝ, F t :=
      hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
        (fun t => mul_nonneg (Real.exp_pos _).le b.nonneg)
        (x := 0) (mul_pos (Real.exp_pos _) (b.pos_of_mem_ball
          (Metric.mem_ball_self b.rOut_pos))).ne'
    have he : laplace χ x = Complex.ofReal (∫ t : ℝ, F t) := by
      rw [laplace, ← integral_complex_ofReal]
      simp only [F, χ, Complex.ofReal_mul, Complex.ofReal_exp]
    exact he.trans_ne (Complex.ofReal_ne_zero.mpr hp.ne')

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
