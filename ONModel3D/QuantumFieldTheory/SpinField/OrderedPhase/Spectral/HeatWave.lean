module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Wave
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The three-dimensional Gaussian Fourier integral in the plane-wave
convention of the lattice field. The positive phase has no factor of
`2π` in its argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation Critical

theorem integrable_heat {t : ℝ} (ht : 0 < t) :
    Integrable (fun q : Point 2 => Real.exp (-t * (∑ i, (q i)^2))) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sum_add
    (b := (t : ℂ)) ht (fun _ : Fin 3 => 0)
  refine hi.norm.congr (.of_forall fun q => ?_)
  simp only [zero_mul,Finset.sum_const_zero,add_zero,Complex.norm_exp,
    ← Complex.ofReal_pow,← Complex.ofReal_sum,← Complex.ofReal_neg,← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem integral_heat_wave {t : ℝ} (ht : 0 < t) (x : Point 2) :
    (∫ q : Point 2, Real.exp (-t * (∑ i, (q i)^2)) * (planeWave q x).re) =
      (Real.sqrt (Real.pi / t))^3 * Real.exp (-(∑ i, (x i)^2) / (4*t)) := by
  let c (i : Fin 3) := (x i : ℂ) * Complex.I
  let F (q : Point 2) := Complex.exp (-(t : ℂ) * ∑ i, (q i : ℂ)^2 + ∑ i, c i * q i)
  have hi : Integrable F := GaussianFourier.integrable_cexp_neg_mul_sum_add (b := (t : ℂ)) ht c
  have he (q : Point 2) : (F q).re =
      Real.exp (-t * (∑ i, (q i)^2)) * (planeWave q x).re := by
    have hq : (∑ i, c i * q i) = (↑(∑ i, q i * x i) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold c
      rw [Complex.ofReal_mul]
      ring
    unfold F
    rw [hq,Complex.exp_add,← Complex.ofReal_neg]
    simp only [← Complex.ofReal_pow,← Complex.ofReal_sum,← Complex.ofReal_mul,
      ← Complex.ofReal_exp,Complex.re_ofReal_mul,planeWave]
  have hc : (∑ i, c i ^ 2) = (↑(-(∑ i, (x i)^2)) : ℂ) := by
    simp only [c,mul_pow,Complex.I_sq,mul_neg_one,Finset.sum_neg_distrib,
      Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_pow]
  have hp : 0 ≤ Real.pi / t := div_nonneg Real.pi_pos.le ht.le
  have hpow : ((Real.pi : ℂ) / (t : ℂ)) ^ (Fintype.card (Fin 3) / 2 : ℂ) =
      (↑((Real.sqrt (Real.pi / t))^3) : ℂ) := by
    rw [Fintype.card_fin,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp,Complex.ofReal_cpow hp]
    push_cast
    congr 1
    ring
  have hF : (∫ q, F q) =
      (↑((Real.sqrt (Real.pi / t))^3 * Real.exp (-(∑ i, (x i)^2) / (4*t))) : ℂ) := by
    unfold F
    rw [GaussianFourier.integral_cexp_neg_mul_sum_add (b := (t : ℂ)) ht c,hpow,hc,
      Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div]
    push_cast
    rfl
  simp only [← he]
  exact (Complex.reCLM.integral_comp_comm hi).trans
    ((congrArg Complex.re hF).trans (Complex.ofReal_re _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
