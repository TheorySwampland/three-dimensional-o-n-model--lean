module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Wave
import NonzeroQFT.RegularityPropagation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scalar spectral integrals on the upper half-plane for nonnegative frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Set
open Critical.Rotation (EnergyPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)

def positive (σ : Measure EnergyPoint) (f : EnergyPoint → ℂ) (r : EnergyPoint → ℝ) (ζ : ℂ) : ℂ :=
  ∫ z, f z * Complex.exp (Complex.I * (ζ * (r z : ℂ))) ∂σ

theorem positive_real (σ : Measure EnergyPoint) (f : EnergyPoint → ℂ)
    (r : EnergyPoint → ℝ) (t : ℝ) :
    positive σ f r (t : ℂ) = ∫ z, f z * Boost.wave (t * r z) ∂σ := by
  simp only [positive, Boost.wave, Complex.ofReal_mul]

private theorem norm_positive_phase_le {ζ : ℂ} {a : ℝ} (hζ : 0 ≤ ζ.im) (ha : 0 ≤ a) :
    ‖Complex.exp (Complex.I * (ζ * (a : ℂ)))‖ ≤ 1 := by
  rw [mul_comm Complex.I, Complex.norm_exp_mul_I, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hζ ha))

variable {σ : Measure EnergyPoint} {f : EnergyPoint → ℂ} {r : EnergyPoint → ℝ}

private theorem positive_measurable (hf : Integrable f σ) (hr : Continuous r) (ζ : ℂ) :
    AEStronglyMeasurable (fun z => f z * Complex.exp (Complex.I * (ζ * (r z : ℂ)))) σ :=
  hf.aestronglyMeasurable.mul (show Continuous (fun z =>
    Complex.exp (Complex.I * (ζ * (r z : ℂ)))) by fun_prop).aestronglyMeasurable

private theorem positive_dominated (hn : ∀ᵐ z ∂σ, 0 ≤ r z) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ∀ᵐ z ∂σ, ‖f z * Complex.exp (Complex.I * (ζ * (r z : ℂ)))‖ ≤ ‖f z‖ := by
  filter_upwards [hn] with z hz
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_positive_phase_le hζ hz)

theorem positive_integrable (hf : Integrable f σ) (hr : Continuous r)
    (hn : ∀ᵐ z ∂σ, 0 ≤ r z) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    Integrable (fun z => f z * Complex.exp (Complex.I * (ζ * (r z : ℂ)))) σ :=
  hf.norm.mono' (positive_measurable hf hr ζ) (positive_dominated hn hζ)

theorem positive_continuousOn (hf : Integrable f σ) (hr : Continuous r)
    (hn : ∀ᵐ z ∂σ, 0 ≤ r z) :
    ContinuousOn (positive σ f r) {ζ : ℂ | 0 ≤ ζ.im} := by
  apply continuousOn_of_dominated (fun ζ _ => positive_measurable hf hr ζ)
    (fun _ hζ => positive_dominated hn hζ) hf.norm
  refine .of_forall fun z => Continuous.continuousOn ?_
  fun_prop

theorem positive_differentiableOn (hf : Integrable f σ) (hr : Continuous r)
    (hn : ∀ᵐ z ∂σ, 0 ≤ r z) :
    DifferentiableOn ℂ (positive σ f r) {ζ : ℂ | 0 < ζ.im} := by
  let μ := σ.withDensity (fun z => ENNReal.ofReal ‖f z‖)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hf.norm.hasFiniteIntegral
  let g (z : EnergyPoint) : ℂ := f z / (‖f z‖ : ℂ)
  let H (ζ : ℂ) (z : EnergyPoint) : ℂ :=
    g z * Complex.exp (Complex.I * (ζ * (max (r z) 0 : ℝ)))
  have he : positive σ f r = fun ζ => ∫ z, H ζ z ∂μ := by
    funext ζ
    rw [positive, integral_withDensity_eq_integral_toReal_smul₀
      hf.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    refine integral_congr_ae ?_
    filter_upwards [hn] with z hz
    simp only [H, g, ENNReal.toReal_ofReal (norm_nonneg _), max_eq_left hz, Complex.real_smul]
    by_cases hfz : f z = 0
    · simp [hfz]
    · have hz0 : (‖f z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hfz
      have hscale : (‖f z‖ : ℂ) * (f z / (‖f z‖ : ℂ)) = f z := by
        rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hz0]
      rw [← mul_assoc (‖f z‖ : ℂ), hscale]
  rw [he]
  apply differentiableOn_integral_of_bounded_holomorphic (H := H) (B := 1)
    (isOpen_lt continuous_const Complex.continuous_im)
  · intro z
    apply Differentiable.differentiableOn
    unfold H
    fun_prop
  · intro ζ _
    have hg : AEStronglyMeasurable g σ := (hf.aestronglyMeasurable.aemeasurable.div
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        hf.aestronglyMeasurable.norm.aemeasurable)).aestronglyMeasurable
    have hmax : Continuous (fun z => max (r z) 0) := hr.max continuous_const
    apply (hg.mono_ac (withDensity_absolutelyContinuous σ _)).mul
    apply Continuous.aestronglyMeasurable
    fun_prop
  · intro ζ hζ z
    have hζ' : 0 < ζ.im := hζ
    have hg : ‖g z‖ ≤ 1 := by
      change ‖f z / (‖f z‖ : ℂ)‖ ≤ 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self_le_one _
    simpa only [H, norm_mul, one_mul] using mul_le_mul hg
      (norm_positive_phase_le hζ'.le (le_max_right (r z) 0)) (norm_nonneg _) zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
