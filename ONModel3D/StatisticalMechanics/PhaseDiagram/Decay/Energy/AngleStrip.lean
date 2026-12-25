module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.SpectralFrame
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy

/-! Continuation of a homogeneous kernel in the rotation angle, from its spectral
measure in summable/laplacian.md. The coordinate cone bounds the growth in the
imaginary direction by the degree of homogeneity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation Set
open QuantumFieldTheory.SpinField.Critical.Rotation (EnergyPoint Plane)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum (place Law)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open NonzeroQFT (coordinateSpectralCone)
open scoped Topology

variable {B : Point 2 → ℝ} {σ : Measure EnergyPoint} {r z : ℝ} {w : ℂ}

/-- The Fourier-Laplace weight at a complex rotation angle. -/
def angleWeight (r z : ℝ) (w : ℂ) (q : EnergyPoint) : ℂ :=
  Complex.exp ((r:ℂ) * (-(Complex.cos w * (q.1:ℂ)) + Complex.I * Complex.sin w * (q.2 0 : ℂ)) +
    Complex.I * ((z * q.2 1 : ℝ) : ℂ))

theorem angleWeight_norm (hr : 0 < r) (hw : 1/2 ≤ Real.cos w.re) {q : EnergyPoint}
    (hq : q ∈ coordinateSpectralCone) :
    ‖angleWeight r z w q‖ ≤ Real.exp (-(r/2 * Real.exp (-|w.im|) * q.1)) := by
  have hE : 0 ≤ q.1 := (abs_nonneg _).trans (hq 0)
  have he : ((r:ℂ) * (-(Complex.cos w * (q.1:ℂ)) + Complex.I * Complex.sin w * (q.2 0 : ℂ)) +
      Complex.I * ((z * q.2 1 : ℝ) : ℂ)).re =
      -(r * (Real.cos w.re * (Real.cosh w.im * q.1 + Real.sinh w.im * q.2 0))) := by
    have hc : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
      rw [Complex.cos_eq,← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.sub_re,
        Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re,mul_zero,sub_zero]
    have hs : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
      rw [Complex.sin_eq,← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.add_im,
        Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add]
    simp [hc,hs]
    ring
  rw [angleWeight,Complex.norm_exp,he,Real.exp_le_exp,neg_le_neg_iff]
  have hs : -(Real.sinh |w.im| * q.1) ≤ Real.sinh w.im * q.2 0 := by
    rw [← Real.abs_sinh]
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hq 0) (abs_nonneg _)
  have hh : Real.exp (-|w.im|) * q.1 ≤ Real.cosh w.im * q.1 + Real.sinh w.im * q.2 0 := by
    rw [← Real.cosh_sub_sinh,Real.cosh_abs]
    linarith
  have hp : 0 ≤ Real.exp (-|w.im|) * q.1 := by positivity
  calc
    _ = r * (1/2 * (Real.exp (-|w.im|) * q.1)) := by ring
    _ ≤ _ := by gcongr

theorem angleWeight_analytic (h : Law B σ) (hr : 0 < r) (hw : 1/2 < Real.cos w.re) :
    AnalyticAt ℂ (fun w => ∫ q, angleWeight r z w q ∂σ) w := by
  refine h.analytic (t := r/2 * Real.exp (-(|w.im|+1))) (fun w => ?_) (fun q => ?_)
    (by positivity) ?_
  · unfold angleWeight
    fun_prop
  · unfold angleWeight
    fun_prop
  have h₁ : ∀ᶠ v : ℂ in 𝓝 w, 1/2 < Real.cos v.re :=
    (Real.continuous_cos.comp Complex.continuous_re).continuousAt.eventually (lt_mem_nhds hw)
  have h₂ : ∀ᶠ v : ℂ in 𝓝 w, |v.im| < |w.im|+1 :=
    (continuous_abs.comp Complex.continuous_im).continuousAt.eventually
      (gt_mem_nhds (lt_add_one |w.im|))
  filter_upwards [h₁,h₂] with v hv hv' q hq
  have hE : 0 ≤ q.1 := (abs_nonneg _).trans (hq 0)
  refine (angleWeight_norm hr hv.le hq).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  gcongr

theorem angleWeight_bound (h : Law B σ) (hs : ∀ t : ℝ, 0 < t → B (place t 0) = B (place 1 0) / t^5)
    (hr : 0 < r) (hw : 1/2 ≤ Real.cos w.re) :
    ‖∫ q, angleWeight r z w q ∂σ‖ ≤ B (place 1 0) / (r/2)^5 * Real.exp (5*|w.im|) := by
  let t := r/2 * Real.exp (-|w.im|)
  have ht : 0 < t := by positivity
  have hv := h.represent t ht 0
  have he : (∫ q : EnergyPoint, Real.exp (-(t*q.1)) ∂σ) = B (place t 0) := by
    apply Complex.ofReal_injective
    rw [← hv,← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp [packetEnergyFourierKernel]
  refine (norm_integral_le_of_norm_le (h.integrable ht) ?_).trans_eq ?_
  · filter_upwards [h.cone] with q hq
    exact angleWeight_norm hr hw hq
  rw [he,hs t ht]
  unfold t
  rw [mul_pow,← Real.exp_natCast_mul,← div_div,div_eq_mul_inv (_ / _),← Real.exp_neg]
  congr 2
  push_cast
  ring

theorem angleWeight_real (h : Law B σ) (hr : 0 < r) {x : ℝ} (hx : 0 < Real.cos x) :
    (∫ q, angleWeight r z x q ∂σ) = (B ![r*Real.cos x,r*Real.sin x,z] : ℂ) := by
  have hh := h.represent (r*Real.cos x) (mul_pos hr hx) (WithLp.toLp 2 ![r*Real.sin x,z])
  rw [place_vector] at hh
  refine Eq.trans ?_ hh
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [angleWeight,packetEnergyFourierKernel,PiLp.inner_apply,Fin.sum_univ_two]
  congr 1
  simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
