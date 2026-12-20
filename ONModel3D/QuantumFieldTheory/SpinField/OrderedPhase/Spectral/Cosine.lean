module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Wave
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! Cosine transforms determine integrable nonnegative even densities.
Reflection makes the complex Fourier integral real. Every continuous
linear functional in the characteristic function is represented by a
frequency vector, using the three coordinate vectors of the test space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory QFTInfra.Foundation Critical
open scoped ComplexConjugate

variable {h k : Point 2 → ℝ}

theorem planeWave_neg_left (q x : Point 2) :
    planeWave (-q) x = conj (planeWave q x) := by
  simp only [planeWave,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,Complex.ofReal_neg,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem integral_even_planeWave (hh : Integrable h) (he : ∀ᵐ q ∂volume, h (-q) = h q)
    (x : Point 2) :
    (∫ q, h q • planeWave q x) = ((∫ q, h q * (planeWave q x).re : ℝ) : ℂ) := by
  let F (q : Point 2) := h q • planeWave q x
  have hI : Integrable F := by
    refine hh.norm.mono' (hh.aestronglyMeasurable.smul
      (continuous_planeWave_left x).aestronglyMeasurable) ?_
    filter_upwards with q
    rw [norm_smul,norm_planeWave,mul_one]
  have hr : conj (∫ q, F q) = ∫ q, F q := by
    rw [← integral_conj]
    refine (integral_congr_ae ?_).trans (integral_neg_eq_self F volume)
    filter_upwards [he] with q hq
    simp only [F,hq,planeWave_neg_left,RCLike.conj_smul]
  refine (Complex.conj_eq_iff_re.mp hr).symm.trans (congrArg Complex.ofReal ?_)
  simpa only [F,Complex.reCLM_apply,Complex.smul_re,smul_eq_mul] using
    (Complex.reCLM.integral_comp_comm hI).symm

private theorem charFunDual_even (hh : Integrable h) (hp : 0 ≤ᵐ[volume] h)
    (he : ∀ᵐ q ∂volume, h (-q) = h q) (L : StrongDual ℝ (Point 2)) :
    charFunDual (volume.withDensity fun q => ENNReal.ofReal (h q)) L =
      ((∫ q, h q * (planeWave q (fun i => L (Pi.single i 1))).re : ℝ) : ℂ) := by
  have hl (q : Point 2) : L q = ∑ i, q i * L (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single q,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Pi.single i (q i) = q i • (Pi.single i 1 : Point 2) := by
      rw [← Pi.single_smul,smul_eq_mul,mul_one]
    rw [hi,map_smul,smul_eq_mul]
  rw [charFunDual_apply,integral_withDensity_eq_integral_toReal_smul₀
    hh.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_even_planeWave hh he]
  apply integral_congr_ae
  filter_upwards [hp] with q hq
  rw [ENNReal.toReal_ofReal hq,hl]
  rfl

theorem ae_eq_of_cosine (hh : Integrable h) (hk : Integrable k)
    (hp : 0 ≤ᵐ[volume] h) (hp' : 0 ≤ᵐ[volume] k)
    (he : ∀ᵐ q ∂volume, h (-q) = h q) (he' : ∀ᵐ q ∂volume, k (-q) = k q)
    (hc : ∀ x : Point 2, (∫ q, h q * (planeWave q x).re) = ∫ q, k q * (planeWave q x).re) :
    h =ᵐ[volume] k := by
  have : IsFiniteMeasure (volume.withDensity fun q => ENNReal.ofReal (h q)) :=
    isFiniteMeasure_withDensity_ofReal hh.hasFiniteIntegral
  have : IsFiniteMeasure (volume.withDensity fun q => ENNReal.ofReal (k q)) :=
    isFiniteMeasure_withDensity_ofReal hk.hasFiniteIntegral
  have hm : (volume.withDensity fun q => ENNReal.ofReal (h q)) =
      volume.withDensity fun q => ENNReal.ofReal (k q) := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_even hh hp he,charFunDual_even hk hp' he',hc]
  have heq := (withDensity_eq_iff_of_sigmaFinite hh.aemeasurable.ennreal_ofReal
    hk.aemeasurable.ennreal_ofReal).mp hm
  filter_upwards [heq,hp,hp'] with q hq h₁ h₂
  exact (ENNReal.ofReal_eq_ofReal_iff h₁ h₂).mp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
