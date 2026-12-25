module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Two window facts for the flat limits of large-charge/exponent.md: the
effect of a dilation by two on the variance of a radial profile, and the
analyticity of the transform of a compact window along one axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory Set QFTInfra.Foundation
open Critical (RealTest windowTransform planeWave continuous_windowTransform)
open Spectral
open ConstructiveQFT.Model.Ising3D.ScalingLimit (radius)
open scoped Topology

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {B : ℝ → ℝ} {u : Point 2 → ℝ}
  {f g : RealTest}

theorem compact_dilate (hf : HasCompactSupport (⇑f)) (hg : ∀ x, g x = f ((1/2 : ℝ) • x)) :
    HasCompactSupport (⇑g) := by
  rw [show ⇑g = fun x => f ((1/2 : ℝ) • x) from funext hg]
  exact hf.comp_smul (by norm_num)

theorem windowTransform_dilate (hg : ∀ x, g x = f ((1/2 : ℝ) • x)) (q : Point 2) :
    windowTransform g q = 8 * windowTransform f ((2 : ℝ) • q) := by
  have he := Measure.integral_comp_smul (volume : Measure (Point 2))
    (fun x => planeWave ((2 : ℝ) • q) x * (f x : ℂ)) (1/2 : ℝ)
  have hw (x : Point 2) : planeWave ((2 : ℝ) • q) ((1/2 : ℝ) • x) = planeWave q x := by
    unfold planeWave
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  simp only [hw,← hg] at he
  refine he.trans ?_
  rw [Module.finrank_fin_fun,show |((1/2 : ℝ) ^ (2+1))⁻¹| = 8 by norm_num,Complex.real_smul]
  norm_num [windowTransform]

/-- Dilating the window by two halves the argument of the profile. -/
theorem ContinuumProfile.variance_dilate (h : ContinuumProfile μ b B u)
    (hr : RotationalVariance μ b) (hf : HasCompactSupport (⇑f))
    (hg : ∀ x, g x = f ((1/2 : ℝ) • x)) :
    Integrable (fun q => B (radius q / 2) * ‖windowTransform f q‖ ^ 2) ∧
      (∫ ω, (ω (directionTest b g)) ^ 2 ∂μ.toMeasure) =
        8 * ∫ q, B (radius q / 2) * ‖windowTransform f q‖ ^ 2 := by
  let H (q : Point 2) := B (radius q / 2) * ‖windowTransform f q‖ ^ 2
  have hc := compact_dilate hf hg
  have he : (fun q => B (radius q) * ‖windowTransform g q‖ ^ 2) =
      fun q => 64 * H ((2 : ℝ) • q) := by
    funext q
    simp only [H,windowTransform_dilate hg,radius_smul zero_le_two,norm_mul]
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    norm_num
    ring
  have hi := (h.radial hr).integrable g hc
  rw [he] at hi
  have hi' : Integrable fun q => H ((2 : ℝ) • q) := by
    simpa only [inv_mul_cancel_left₀ (show (64 : ℝ) ≠ 0 by norm_num)] using
      hi.const_mul ((64 : ℝ)⁻¹)
  refine ⟨(integrable_comp_smul_iff volume H two_ne_zero).mp hi',?_⟩
  rw [(h.radial hr).variance g hc,he,integral_const_mul,Measure.integral_comp_smul,
    Module.finrank_fin_fun,smul_eq_mul,← mul_assoc]
  norm_num [H]

/-- The transform along the first axis, for a complex frequency. -/
def axisTransform (f : RealTest) (z : ℂ) : ℂ :=
  ∫ x : Point 2, Complex.exp (z * ((x 0 : ℂ) * Complex.I)) * (f x : ℂ)

theorem axisTransform_ofReal (f : RealTest) (t : ℝ) :
    axisTransform f t = windowTransform f (t • Pi.single 0 1) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [planeWave,Pi.single_apply,mul_assoc]

theorem differentiable_axisTransform (hf : HasCompactSupport (⇑f)) :
    Differentiable ℂ (axisTransform f) := by
  intro z
  let F (z : ℂ) (x : Point 2) := Complex.exp (z * ((x 0 : ℂ) * Complex.I)) * (f x : ℂ)
  let F' (z : ℂ) (x : Point 2) :=
    Complex.exp (z * ((x 0 : ℂ) * Complex.I)) * ((x 0 : ℂ) * Complex.I) * (f x : ℂ)
  have hfc : Continuous fun x : Point 2 => (f x : ℂ) :=
    Complex.continuous_ofReal.comp f.continuous
  have hfs : HasCompactSupport fun x : Point 2 => (f x : ℂ) := hf.comp_left Complex.ofReal_zero
  have hF (w : ℂ) : Continuous (F w) := by
    unfold F
    fun_prop
  have hF' : Continuous (F' z) := by
    unfold F'
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x => Real.exp ((‖z‖ + 1) * |x 0|) * |x 0| * |f x|)
    (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall fun w => (hF w).aestronglyMeasurable)
    ((hF z).integrable_of_hasCompactSupport hfs.mul_left) hF'.aestronglyMeasurable
    (Eventually.of_forall fun x w hw => ?_) ?_
    (Eventually.of_forall fun x w _ => ?_)).2.differentiableAt
  · have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_sub_norm_le w z
      have := mem_ball_iff_norm.mp hw
      linarith
    simp only [F',norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)) (abs_nonneg _))
      (abs_nonneg _)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
  · have hs : HasCompactSupport fun x : Point 2 => |f x| := hf.comp_left abs_zero
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_left
  · exact (hasDerivAt_mul_const ((x 0 : ℂ) * Complex.I)).cexp.mul_const _

/-- The transform of a window with nonzero integral cannot vanish on an
interval of the axis. -/
theorem integral_eq_zero_of_eventually (hf : HasCompactSupport (⇑f)) {t : ℝ}
    (hz : ∀ᶠ s in 𝓝 t, windowTransform f (s • Pi.single 0 1) = 0) : (∫ x, f x) = 0 := by
  have ha : AnalyticOnNhd ℝ (fun s : ℝ => axisTransform f s) univ := fun s _ =>
    ((differentiable_axisTransform hf).analyticAt (s : ℂ)).restrictScalars.comp
      (Complex.ofRealCLM.analyticAt s)
  have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ t)
    (hz.mono fun s hs => (axisTransform_ofReal f s).trans hs) (mem_univ 0)
  simp only [axisTransform,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,Pi.zero_apply,
    integral_complex_ofReal] at he
  exact_mod_cast he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
