module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Axis
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Regular
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Strip
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform bounds for the smoothed inverse transform and its first
derivative in ising-ii/prism/sampling.md, lines 32–37 and 72–82. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Complex
open scoped ContDiff

def smooth (f : ℂ → ℂ) (h : ℝ → ℂ) : ℝ → ℂ :=
  inverseLine (fun z => f z * laplace h z)

theorem smooth_apply (f : ℂ → ℂ) (h : ℝ → ℂ) (t : ℝ) :
    smooth f h t = (∫ y : ℝ, exp (-((t : ℂ) * I) * (y : ℂ)) *
      (f (y * I) * laplace h (y * I))) / (2 * (Real.pi : ℂ)) := rfl

variable {h : ℝ → ℂ} {C : ℝ}

theorem exists_smooth_bound (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℂ → ℂ, Continuous (fun y : ℝ => f (y * I)) →
      (∀ y : ℝ, ‖f (y * I)‖ ≤ C) →
      ContDiff ℝ 1 (smooth f h) ∧ (∀ t, ‖smooth f h t‖ ≤ K) ∧
        (∀ t, ‖deriv (smooth f h) t‖ ≤ K) := by
  let H (y : ℝ) := laplace h (y * I)
  let A := C * ∫ y, ‖H y‖
  let B := C * ∫ y, |y| * ‖H y‖
  let d := 2 * (Real.pi : ℂ)
  have hA : 0 ≤ A := mul_nonneg hC (integral_nonneg fun y => norm_nonneg _)
  refine ⟨max A B / ‖d‖, div_nonneg (hA.trans (le_max_left _ _)) (norm_nonneg _), ?_⟩
  intro f hf hb
  let φ (y : ℝ) := f (y * I) * H y
  have hi : Integrable φ :=
    (integrable_axis hc hs).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)
  have h₀ (y : ℝ) : ‖φ y‖ ≤ C * ‖H y‖ := by
    unfold φ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  have h₁ (y : ℝ) : |y| * ‖φ y‖ ≤ C * (|y| * ‖H y‖) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₀ y) (abs_nonneg _)
  have hm : Integrable (fun y : ℝ => |y| * ‖φ y‖) := by
    refine ((integrable_axis_moment hc hs).const_mul C).mono'
      (continuous_id.abs.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable) ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact h₁ y
  have ha : (∫ y, ‖φ y‖) ≤ A := by
    refine (integral_mono hi.norm ((integrable_axis hc hs).norm.const_mul C) h₀).trans_eq ?_
    exact integral_const_mul _ _
  have hb' : (∫ y, |y| * ‖φ y‖) ≤ B := by
    refine (integral_mono hm ((integrable_axis_moment hc hs).const_mul C) h₁).trans_eq ?_
    exact integral_const_mul _ _
  refine ⟨(contDiff_fourier hi hm).div_const d, fun t => ?_, fun t => ?_⟩
  · change ‖fourier φ t / d‖ ≤ _
    rw [norm_div]
    exact div_le_div_of_nonneg_right
      (((norm_fourier_le φ t).trans ha).trans (le_max_left _ _)) (norm_nonneg _)
  · change ‖deriv (fun s => fourier φ s / d) t‖ ≤ _
    rw [deriv_div_const, norm_div]
    exact div_le_div_of_nonneg_right
      (((norm_deriv_fourier_le hi hm t).trans hb').trans (le_max_right _ _)) (norm_nonneg _)

theorem norm_smooth_sub_le {f : ℂ → ℂ} {K : ℝ}
    (hd : ContDiff ℝ 1 (smooth f h)) (hb : ∀ t, ‖deriv (smooth f h) t‖ ≤ K) (s t : ℝ) :
    ‖smooth f h s - smooth f h t‖ ≤ K * |s - t| := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd.differentiable one_ne_zero z) (fun z _ => hb z) (Set.mem_univ t) (Set.mem_univ s)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
end
