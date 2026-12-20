module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Translate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fourier pairing of a real Schwartz window. The product of its
transform and its conjugate uses the difference of the two spatial
variables. The real part has an integrable product bound, so it can
also be paired with any integrable frequency weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation Critical

theorem integrable_window_product (f : RealTest) :
    Integrable (fun p : Point 2 × Point 2 => f p.1 * f p.2) :=
  f.integrable.mul_prod f.integrable

theorem norm_sq_windowTransform_eq_integral (f : RealTest) (q : Point 2) :
    ‖windowTransform f q‖ ^ 2 = ∫ p : Point 2 × Point 2,
      f p.1 * f p.2 * (planeWave q (p.1 - p.2)).re := by
  let F (p : Point 2 × Point 2) := ((f p.1 * f p.2 : ℝ) : ℂ) * planeWave q (p.1 - p.2)
  have hI : Integrable F := by
    have hc : Continuous (fun p : Point 2 × Point 2 => planeWave q (p.1 - p.2)) :=
      (continuous_planeWave q).comp (continuous_fst.sub continuous_snd)
    exact (integrable_window_product f).ofReal.mul_bdd hc.aestronglyMeasurable
      (c := 1) (.of_forall fun p => (norm_planeWave _ _).le)
  have he : (∫ p, F p) = ((‖windowTransform f q‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← windowTransform_neg,
      windowTransform,windowTransform,← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with p
    have hs : planeWave q (-p.2) = planeWave (-q) p.2 := by
      simp only [planeWave,Pi.neg_apply,mul_neg,neg_mul]
    simp only [F,Complex.ofReal_mul,sub_eq_add_neg,planeWave_add,hs]
    ring
  have hr := (Complex.reCLM.integral_comp_comm hI).symm
  rw [he] at hr
  simpa only [Complex.reCLM_apply,Complex.ofReal_re,F,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero] using hr

theorem integral_window_pair {v : Point 2 → ℝ} (hv : Integrable v) (f : RealTest) :
    (∫ q, v q * ‖windowTransform f q‖^2) =
      ∫ p : Point 2 × Point 2, f p.1 * f p.2 * ∫ q, v q * (planeWave q (p.1 - p.2)).re := by
  let F (q : Point 2) (p : Point 2 × Point 2) :=
    v q * (f p.1 * f p.2) * (planeWave q (p.1 - p.2)).re
  have hI : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc : Continuous (fun z : Point 2 × Point 2 × Point 2 =>
        (planeWave z.1 (z.2.1 - z.2.2)).re) := by
      unfold planeWave
      fun_prop
    refine (hv.mul_prod (integrable_window_product f)).mul_bdd hc.aestronglyMeasurable
      (c := 1) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (norm_planeWave _ _)
  calc
    _ = ∫ q, ∫ p, F q p := by
      simp_rw [norm_sq_windowTransform_eq_integral,← integral_const_mul]
      simp only [F,mul_assoc]
    _ = ∫ p, ∫ q, F q p := integral_integral_swap hI
    _ = _ := by
      simp_rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => integral_congr_ae (.of_forall fun q => ?_))
      dsimp only [F]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
