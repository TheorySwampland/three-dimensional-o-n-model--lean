module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Wave
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Polarization with a translate of a real window recovers each cosine
coefficient of the spectral measure weighted by the squared transform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation Critical

theorem planeWave_neg (q x : Point 2) :
    planeWave (-q) x = starRingEnd ℂ (planeWave q x) := by
  simp only [planeWave,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,Complex.ofReal_neg,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem windowTransform_neg (f : RealTest) (q : Point 2) :
    windowTransform f (-q) = starRingEnd ℂ (windowTransform f q) := by
  rw [windowTransform,windowTransform,← integral_conj]
  simp only [planeWave_neg,map_mul,Complex.conj_ofReal]

theorem norm_windowTransform_neg (f : RealTest) (q : Point 2) :
    ‖windowTransform f (-q)‖ = ‖windowTransform f q‖ := by
  rw [windowTransform_neg,Complex.norm_conj]

theorem planeWave_add (q x y : Point 2) :
    planeWave q (x + y) = planeWave q x * planeWave q y := by
  simp only [planeWave,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,
    add_mul,Complex.exp_add]

theorem windowTransform_translate (f : RealTest) (q x : Point 2) :
    windowTransform (f.compSubConstCLM ℝ x) q = planeWave q x * windowTransform f q := by
  rw [windowTransform,windowTransform,← integral_add_right_eq_self _ x,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [SchwartzMap.compSubConstCLM_apply,add_sub_cancel_right,planeWave_add,mul_assoc,mul_left_comm]

theorem windowTransform_add (f g : RealTest) (q : Point 2) :
    windowTransform (f + g) q = windowTransform f q + windowTransform g q := by
  have hi (u : RealTest) : Integrable fun y => planeWave q y * (u y : ℂ) := by
    refine (u.integrable (μ := volume)).norm.mono'
      (((continuous_planeWave q).mul (Complex.continuous_ofReal.comp u.continuous)).aestronglyMeasurable)
      ?_
    filter_upwards with y
    rw [norm_mul,norm_planeWave,one_mul,Complex.norm_real]
  simp only [windowTransform,add_apply,Complex.ofReal_add,mul_add,integral_add (hi f) (hi g)]

theorem norm_sq_windowTransform_add_translate (f : RealTest) (q x : Point 2) :
    ‖windowTransform (f + f.compSubConstCLM ℝ x) q‖ ^ 2 =
      (2 + 2 * (planeWave q x).re) * ‖windowTransform f q‖ ^ 2 := by
  rw [windowTransform_add,windowTransform_translate,← one_add_mul,norm_mul,mul_pow,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,norm_planeWave,one_mul,Complex.conj_re]
  norm_num

theorem integral_window_cosine {h : Point 2 → ℝ}
    (hh : ∀ f : RealTest, HasCompactSupport (⇑f) →
      Integrable (fun q => h q * ‖windowTransform f q‖ ^ 2))
    (f : RealTest) (hf : HasCompactSupport (⇑f)) (x : Point 2) :
    (∫ q, h q * ‖windowTransform f q‖ ^ 2 * (planeWave q x).re) =
      ((∫ q, h q * ‖windowTransform (f + f.compSubConstCLM ℝ x) q‖ ^ 2) -
        2 * (∫ q, h q * ‖windowTransform f q‖ ^ 2)) / 2 := by
  have ht : HasCompactSupport (⇑(f.compSubConstCLM ℝ x)) :=
    hf.comp_homeomorph (Homeomorph.subRight x)
  have he (q : Point 2) : h q * ‖windowTransform f q‖ ^ 2 * (planeWave q x).re =
      (h q * ‖windowTransform (f + f.compSubConstCLM ℝ x) q‖ ^ 2 -
        2 * (h q * ‖windowTransform f q‖ ^ 2)) / 2 := by
    rw [norm_sq_windowTransform_add_translate]
    ring
  simp_rw [he]
  rw [integral_div,integral_sub (hh _ (hf.add ht)) ((hh _ hf).const_mul 2),integral_const_mul]

/-- Equality on the squares of compact real windows implies equality on
all cosine modes, with the same fixed window on both sides. -/
theorem cosine_eq_of_integral_window_eq {h k : Point 2 → ℝ}
    (hh : ∀ f : RealTest, HasCompactSupport (⇑f) →
      Integrable (fun q => h q * ‖windowTransform f q‖ ^ 2))
    (hk : ∀ f : RealTest, HasCompactSupport (⇑f) →
      Integrable (fun q => k q * ‖windowTransform f q‖ ^ 2))
    (he : ∀ f : RealTest, HasCompactSupport (⇑f) →
      (∫ q, h q * ‖windowTransform f q‖ ^ 2) = ∫ q, k q * ‖windowTransform f q‖ ^ 2)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) (x : Point 2) :
    (∫ q, h q * ‖windowTransform f q‖ ^ 2 * (planeWave q x).re) =
      ∫ q, k q * ‖windowTransform f q‖ ^ 2 * (planeWave q x).re := by
  have ht : HasCompactSupport (⇑(f.compSubConstCLM ℝ x)) :=
    hf.comp_homeomorph (Homeomorph.subRight x)
  rw [integral_window_cosine hh f hf,integral_window_cosine hk f hf,
    he (f + f.compSubConstCLM ℝ x) (hf.add ht),he f hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
