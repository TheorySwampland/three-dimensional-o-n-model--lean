module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Size
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator.Result
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The imaginary part of the unnormalized insertion at the wall gives
a sine in the real tilted ensemble. The absolute value of the complex
partition function is bounded by that real partition function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall

open LeeYang (mean bias continuous_bias prior partition)
open MeasureTheory
open Response (Z avg)

variable {I : Type*} [Fintype I] {N : ℕ+} {H : (I → Spin N) → ℝ} {t : ℝ}

theorem real_avg (H F : (I → Spin N) → ℝ) (a j : Fin N) (S : Finset I) (b : ℝ) (y : I) :
    avg H (Beam.wall a j S b y 0) (fun σ => (F σ : ℂ)) = (mean (add H j S b) F : ℂ) := by
  rw [← Denominator.avg_zero]
  simp only [avg,Z,Beam.wall,zero_mul,Complex.ofReal_zero,mul_zero,sub_zero,add,
    Complex.ofReal_add,Pi.zero_apply,add_zero]

private theorem partition_bound (hH : Continuous H) (a j : Fin N) (S : Finset I) (b : ℝ)
    (y : I) (t : ℝ) :
    ‖Z H (Beam.wall a j S b y t)‖ ≤ partition (add H j S b) := by
  refine norm_integral_le_of_norm_le
    ((add_continuous hH j S b).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun σ => ?_)
  simp only [Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Beam.wall,
    Complex.sub_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,sub_zero,add,le_refl]

theorem sine_le (hH : Continuous H) (a j : Fin N) (S : Finset I) (b : ℝ)
    (x y : I) (ht : |t| ≤ 1/4) :
    |mean (add H j S b) (fun σ => bias x a σ * Real.sin (t * bias y a σ))| ≤
      ‖avg H (Beam.wall a j S b y t) (fun σ => (bias x a σ : ℂ))‖ := by
  let f := Beam.wall a j S b y t
  let G (σ : I → Spin N) := (bias x a σ : ℂ) * Complex.exp ((H σ : ℂ) + f σ)
  have hf : Continuous f := Signal.continuous_wall ..
  have hc : Continuous G :=
    (Complex.continuous_ofReal.comp (continuous_bias x a)).mul (Denominator.continuous_weight hH hf)
  have hi := hc.integrable_of_hasCompactSupport (μ := prior I N) (.of_compactSpace _)
  have he : (∫ σ, G σ ∂prior I N).im =
      -(∫ σ, bias x a σ * Real.sin (t * bias y a σ) * Real.exp (add H j S b σ) ∂prior I N) := by
    refine (integral_im hi).symm.trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change (G σ).im = _
    simp only [G,f,Beam.wall,Complex.mul_im,zero_mul,Complex.exp_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
      Complex.I_mul_re,Complex.I_im,zero_sub,zero_add,neg_zero,sub_zero,Real.sin_neg,add]
    ring
  have hn := Denominator.nonzero hH hf (Signal.wall_im a j S b y ht)
  rw [mean,abs_div,abs_of_pos (LeeYang.partition_pos (add_continuous hH j S b)),
    ← abs_neg,← he,avg,norm_div]
  exact div_le_div₀ (norm_nonneg _) (Complex.abs_im_le_norm _) (norm_pos_iff.mpr hn)
    (partition_bound hH a j S b y t)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall
