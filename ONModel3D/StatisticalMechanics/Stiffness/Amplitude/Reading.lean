module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Covariance
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Newton

/-! The local average of the spin spectrum is a combination of four moments of
the fluctuation field. A Newton covariance in the scaling limit therefore fixes
the limit of every such average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open Filter MeasureTheory SchwartzMap QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase
open Critical (RealTest)
open scoped ComplexConjugate Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {u v : SpinSpace N}
  {F : Momentum → ℂ}

/-- The sesquilinear extension of the moment to complex waves. -/
def reading (ν : ProbabilityMeasure (SpinConfiguration N)) (u v : SpinSpace N) (R : Scale)
    (φ ψ : 𝓢(Space, ℂ)) : ℂ :=
  ((moment ν u v R (part Complex.reCLM φ) (part Complex.reCLM ψ) +
    moment ν u v R (part Complex.imCLM φ) (part Complex.imCLM ψ) : ℝ) : ℂ) +
  ((moment ν u v R (part Complex.reCLM φ) (part Complex.imCLM ψ) -
    moment ν u v R (part Complex.imCLM φ) (part Complex.reCLM ψ) : ℝ) : ℂ) * Complex.I

theorem hasSum_reading_wave (ht : IsTranslationInvariant ν) (R : Scale) (φ ψ : 𝓢(Space, ℂ)) :
    HasSum (fun q : Site × Site => conj (wave φ (samplePoint R q.1)) *
      wave ψ (samplePoint R q.2) * (spinKernel ν u v (q.2 - q.1) : ℂ))
      ((R.val ^ 5 : ℝ) * reading ν u v R φ ψ) := by
  have h (A B : ℂ →L[ℝ] ℝ) := hasSum_moment ht u v R (part A φ) (part B ψ)
  have h₁ := Complex.hasSum_ofReal.mpr
    ((h Complex.reCLM Complex.reCLM).add (h Complex.imCLM Complex.imCLM))
  have h₂ := Complex.hasSum_ofReal.mpr
    ((h Complex.reCLM Complex.imCLM).sub (h Complex.imCLM Complex.reCLM))
  convert h₁.add (h₂.mul_right Complex.I) using 1
  · funext q
    simp only [part_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    generalize wave φ (samplePoint R q.1) = a
    generalize wave ψ (samplePoint R q.2) = b
    apply Complex.ext <;> simp <;> ring
  · rw [reading]
    push_cast
    ring

theorem average_eq_reading (ht : IsTranslationInvariant ν) (h : HasSymbol (spinKernel ν u v) 0 F)
    {R : Scale} {φ : 𝓢(Space, ℂ)} (hR : Fits R φ) :
    average R φ (fun k => momentumSq k * F k) = reading ν u v R φ (energy φ) := by
  have hp : ((R.val ^ 5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 5 R.property.ne')
  exact mul_left_cancel₀ hp ((hasSum_average h hR).unique (hasSum_reading_wave ht R φ (energy φ)))

theorem integral_part_sq (φ : 𝓢(Space, ℂ)) :
    (∫ x, part Complex.reCLM φ x * part Complex.reCLM φ x) +
      (∫ x, part Complex.imCLM φ x * part Complex.imCLM φ x) = ∫ p, ‖φ p‖ ^ 2 := by
  have hi (f : RealTest) : Integrable (fun x => f x * f x) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f f).integrable
  rw [← integral_add (hi _) (hi _), ← SchwartzMap.integral_norm_sq_fourier]
  have h : MeasurableEmbedding (@WithLp.toLp 2 (Fin 3 → ℝ)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.measurableEmbedding
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (Complex.normSq_apply (wave φ x)).symm.trans (Complex.normSq_eq_norm_sq _)

theorem tendsto_reading {a : ℝ}
    (hl : ∀ f g : RealTest, Tendsto (fun R : Scale => moment ν u v R f g) atTop
      (𝓝 (a * newtonPair f g))) (φ : 𝓢(Space, ℂ)) :
    Tendsto (fun R : Scale => reading ν u v R φ (energy φ)) atTop
      (𝓝 ((a * ∫ p, ‖φ p‖ ^ 2 : ℝ) : ℂ)) := by
  have h (A B : ℂ →L[ℝ] ℝ) := hl (part A φ) (part B (energy φ))
  simp only [← negativeLaplace_part, newtonPair_negativeLaplace] at h
  have h₁ := (h Complex.reCLM Complex.reCLM).add (h Complex.imCLM Complex.imCLM)
  have h₂ := (h Complex.reCLM Complex.imCLM).sub (h Complex.imCLM Complex.reCLM)
  rw [← mul_add, integral_part_sq] at h₁
  simp only [mul_comm (part Complex.imCLM φ _) (part Complex.reCLM φ _), sub_self] at h₂
  have hc := ((Complex.continuous_ofReal.tendsto _).comp h₁).add
    (((Complex.continuous_ofReal.tendsto _).comp h₂).mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, negativeLaplace_part] at hc
  exact hc

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
