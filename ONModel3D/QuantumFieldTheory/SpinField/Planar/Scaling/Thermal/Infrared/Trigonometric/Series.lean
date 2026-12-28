module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp

/-! A finite cosine series from real interval tests. Evenness is used
only after Fourier inversion, by averaging the two opposite angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric

open AddCircle Real MeasureTheory
open scoped ComplexConjugate

local instance : Fact (0 < 2*π) := ⟨by positivity⟩

variable {f : ℝ → ℝ}

def circle (hf : Continuous f) (hp : Function.Periodic f (2*π)) : C(AddCircle (2*π),ℂ) :=
  ⟨(hp.comp Complex.ofReal).lift,
    continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hf)⟩

theorem wave (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (2*π)) = Complex.exp ((n:ℂ) * t * Complex.I) := by
  rw [fourier_coe_apply,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  have h : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem wave_re (n : ℤ) (t : ℝ) :
    (fourier n (t : AddCircle (2*π))).re = cos (n*t) := by
  rw [wave,← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem wave_im (n : ℤ) (t : ℝ) :
    (fourier n (t : AddCircle (2*π))).im = sin (n*t) := by
  rw [wave,← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]

theorem zero_coefficient (hf : Continuous f) (hp : Function.Periodic f (2*π)) (n : ℤ)
    (hc : (∫ t in (0:ℝ)..2*π, cos (n*t) * f t) = 0)
    (hs : (∫ t in (0:ℝ)..2*π, sin (n*t) * f t) = 0) :
    fourierCoeff (circle hf hp) n = 0 := by
  let g := fun t : ℝ => fourier (-n) (t : AddCircle (2*π)) * (f t : ℂ)
  have hg : Continuous g :=
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' (2*π))).mul
      (Complex.continuous_ofReal.comp hf)
  have hi := hg.intervalIntegrable 0 (2*π) (μ := volume)
  rw [fourierCoeff_eq_intervalIntegral _ n 0,zero_add]
  change (1 / (2 * π)) • (∫ t in (0:ℝ)..2*π, g t) = 0
  suffices h : (∫ t in (0:ℝ)..2*π, g t) = 0 by rw [h,smul_zero]
  apply Complex.ext
  · change Complex.reCLM (∫ t in (0:ℝ)..2*π, g t) = 0
    rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
    simpa only [Complex.reCLM_apply,g,Complex.mul_re,wave_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Int.cast_neg,neg_mul,cos_neg] using! hc
  change Complex.imCLM (∫ t in (0:ℝ)..2*π, g t) = 0
  rw [← Complex.imCLM.intervalIntegral_comp_comm hi]
  simp only [Complex.imCLM_apply,g,Complex.mul_im,wave_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,Int.cast_neg,neg_mul,sin_neg,intervalIntegral.integral_neg,hs,neg_zero]

theorem series (hf : Continuous f) (hp : Function.Periodic f (2*π)) (he : ∀ t, f (-t) = f t)
    (N : ℕ) (hz : ∀ n : ℕ, N < n → (∫ t in (0:ℝ)..2*π, cos (n*t) * f t) = 0 ∧
      (∫ t in (0:ℝ)..2*π, sin (n*t) * f t) = 0) :
    ∃ a : ℤ → ℝ, ∀ t : ℝ, f t = ∑ n ∈ Finset.Icc (-(N:ℤ)) N, a n * cos (n.natAbs*t) := by
  let F := circle hf hp
  let s := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have hs : ∀ n ∉ s, fourierCoeff F n = 0 := by
    intro n hn
    simp only [s,Finset.mem_Icc] at hn
    obtain ⟨h₁,h₂⟩ := hz n.natAbs (by omega)
    apply zero_coefficient hf hp n
    · rcases le_total 0 n with h|h
      · simpa only [Nat.cast_natAbs,abs_of_nonneg h] using h₁
      simpa only [Nat.cast_natAbs,abs_of_nonpos h,Int.cast_neg,neg_mul,cos_neg] using h₁
    rcases le_total 0 n with h|h
    · simpa only [Nat.cast_natAbs,abs_of_nonneg h] using h₂
    simpa only [Nat.cast_natAbs,abs_of_nonpos h,Int.cast_neg,neg_mul,sin_neg,
      intervalIntegral.integral_neg,neg_eq_zero] using h₂
  have hm : Summable (fourierCoeff F) := summable_of_ne_finset_zero hs
  have hm' (t : ℝ) : (f t : ℂ) = ∑ n ∈ s, fourierCoeff F n * fourier n (t : AddCircle (2*π)) :=
    (has_pointwise_sum_fourier_series_of_summable hm (t : AddCircle (2*π))).unique
      (hasSum_sum_of_ne_finset_zero fun n hn => by rw [hs n hn,zero_smul])
  refine ⟨fun n => (fourierCoeff F n).re,fun t => ?_⟩
  have h₁ := congrArg Complex.re (hm' t)
  have h₂ := congrArg Complex.re (hm' (-t))
  rw [he] at h₂
  simp only [Complex.ofReal_re,Complex.re_sum] at h₁ h₂
  have hw (n : ℤ) : cos (n.natAbs*t) = cos (n*t) := by
    rw [Nat.cast_natAbs]
    rcases le_total 0 n with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,Int.cast_neg,neg_mul,cos_neg]
  conv_lhs => rw [← add_halves (f t),h₁]; rhs; rw [← h₁,h₂]
  rw [← add_div,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.mul_re,Complex.mul_re,wave_re,wave_re,wave_im,wave_im,mul_neg,cos_neg,sin_neg,hw]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric
end
