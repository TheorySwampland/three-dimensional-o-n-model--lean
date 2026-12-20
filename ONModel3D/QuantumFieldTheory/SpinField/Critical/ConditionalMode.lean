module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.FramePolynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.HankelTest
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Conditional Fourier coefficients of the normal angle, given both
transverse angles. All coefficients are real and Hankel positive on
one common set of full marginal measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter UnitAddTorus
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {u : Fin 2 → Site} {v : Site}

section Kernel

variable (μ : Measure (TransverseTorus × UnitAddCircle)) [IsFiniteMeasure μ]

def conditionalMode (q : TransverseTorus) (n : ℕ) : ℂ :=
  ∫ t, fourier (n:ℤ) t ∂μ.condKernel q

theorem norm_conditionalMode_le (q : TransverseTorus) (n : ℕ) :
    ‖conditionalMode μ q n‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards with t
  simp [fourier_apply]

theorem integrable_conditionalMode (n : ℕ) :
    Integrable (fun q => conditionalMode μ q n) μ.fst :=
  (Integrable.integral_condKernel (ρ := μ)
    (f := fun z => fourier (n:ℤ) z.2) (((fourier (n:ℤ)).continuous.comp
      continuous_snd).integrable_of_hasCompactSupport (.of_compactSpace _)))

theorem weightedMode_disintegrate (P : C(TransverseTorus,ℂ)) (n : ℕ) :
    weightedMode μ P n = ∫ q, ‖P q‖^2 • conditionalMode μ q n ∂μ.fst := by
  let f (z : TransverseTorus × UnitAddCircle) := ‖P z.1‖^2 • fourier (n:ℤ) z.2
  have hi : Integrable f μ := (by unfold f; fun_prop : Continuous f).integrable_of_hasCompactSupport
    (.of_compactSpace _)
  exact (Measure.integral_condKernel hi).symm.trans
    (integral_congr_ae (Eventually.of_forall fun q =>
      integral_smul (μ := μ.condKernel q) (‖P q‖^2) (fourier (n:ℤ))))

theorem integrable_weightedMode (P : C(TransverseTorus,ℂ)) (n : ℕ) :
    Integrable (fun q => ‖P q‖^2 • conditionalMode μ q n) μ.fst := by
  let f (z : TransverseTorus × UnitAddCircle) := ‖P z.1‖^2 • fourier (n:ℤ) z.2
  have hi : Integrable f μ := (by unfold f; fun_prop : Continuous f).integrable_of_hasCompactSupport
    (.of_compactSpace _)
  exact hi.integral_condKernel.congr (Eventually.of_forall fun q =>
    integral_smul (μ := μ.condKernel q) (‖P q‖^2) (fourier (n:ℤ)))

theorem weightedMode_re (P : C(TransverseTorus,ℂ)) (n : ℕ) :
    (weightedMode μ P n).re = ∫ q, ‖P q‖^2 * (conditionalMode μ q n).re ∂μ.fst := by
  rw [weightedMode_disintegrate]
  simpa only [map_smul,smul_eq_mul,Complex.reCLM_apply] using
    (Complex.reCLM.integral_comp_comm (integrable_weightedMode μ P n)).symm

theorem weightedMode_im (P : C(TransverseTorus,ℂ)) (n : ℕ) :
    (weightedMode μ P n).im = ∫ q, ‖P q‖^2 * (conditionalMode μ q n).im ∂μ.fst := by
  rw [weightedMode_disintegrate]
  simpa only [map_smul,smul_eq_mul,Complex.imCLM_apply] using
    (Complex.imCLM.integral_comp_comm (integrable_weightedMode μ P n)).symm

end Kernel

theorem FrameReflection.conditionalMode_hankel (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, HankelPositive (fun n => (conditionalMode μ q n).re) := by
  let μ := (frameLaw ρ u v).toMeasure
  apply hankel_ae_of_mode_tests (fun n => (integrable_conditionalMode μ n).re)
  intro P hP
  have hh := h.weightedMode_hankel hρ P hP
  simp_rw [weightedMode_re] at hh
  exact hh

theorem FrameReflection.conditionalMode_real (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, ∀ n, (conditionalMode μ q n).im = 0 := by
  let μ := (frameLaw ρ u v).toMeasure
  refine ae_all_iff.mpr fun n => ?_
  let H (q) := (conditionalMode μ q n).im
  have hi : Integrable H μ.fst := (integrable_conditionalMode μ n).im
  have hz (P) (hP : P ∈ modeSpan (Fin 2)) : (∫ q, ‖P q‖^2 * H q ∂μ.fst) = 0 :=
    (weightedMode_im μ P n).symm.trans (h.weightedMode_real hρ P hP n)
  have hp : 0 ≤ᵐ[μ.fst] H := ae_nonneg_of_mode_tests hi fun P hP => (hz P hP).ge
  have hn : 0 ≤ᵐ[μ.fst] -H := by
    apply ae_nonneg_of_mode_tests hi.neg
    intro P hP
    simp only [Pi.neg_apply,mul_neg,integral_neg,hz P hP,neg_zero,le_refl]
  filter_upwards [hp,hn] with q h1 h2
  exact le_antisymm (neg_nonneg.mp h2) h1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
