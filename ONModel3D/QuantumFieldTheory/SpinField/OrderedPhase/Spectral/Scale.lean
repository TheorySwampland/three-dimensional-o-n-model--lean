module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Center
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! In physical frequency coordinates the covariance density is multiplied
by `R⁻²` and each sampled transform by `R⁻³`. The three-dimensional
change of variables then leaves the factor `R⁻⁵` of the squared field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter QFTInfra.Foundation Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {G : Site → ℝ} {w : Point 2 → ℝ} {A : C(Spin N,ℝ)} {b : SpinSpace N}

def scaledDensity (w : Point 2 → ℝ) (r : Scale) (q : Point 2) : ℝ :=
  r.val⁻¹ ^ 2 * w (r.val⁻¹ • q)

def spacing (r : Scale) : Critical.Spacing := ⟨r.val⁻¹,inv_pos.mpr r.property⟩

theorem vanishing_spacing {R : ℕ → Scale} (hR : Tendsto R atTop atTop) :
    Vanishing (fun n => spacing (R n)) :=
  (tendsto_Ioi_atTop.mp hR).inv_tendsto_atTop

theorem sampledTransform_eq_polynomial (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (q : Point 2) :
    sampledTransform (spacing R) f q =
      R.val⁻¹ ^ 3 • frequencyPolynomial (compactSample R f hf).support
        (fun x => f (samplePoint R x)) (R.val⁻¹ • q) := by
  have he (x : Site) : planeWave (R.val⁻¹ • q) (latticePoint 1 x) =
      planeWave q (samplePoint R x) := by
    rw [samplePoint_eq_latticePoint]
    exact planeWave_scale (spacing R) x q
  simp only [sampledTransform,spacing,frequencyPolynomial,Finset.smul_sum,he,
    ← samplePoint_eq_latticePoint]
  apply tsum_eq_sum
  intro x hx
  rw [← compactSample_apply R f hf x,Finsupp.notMem_support_iff.mp hx,
    Complex.ofReal_zero,mul_zero,smul_zero]

private theorem scaled_integrand (w : Point 2 → ℝ) (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (q : Point 2) :
    scaledDensity w R q * ‖sampledTransform (spacing R) f q‖^2 =
      R.val⁻¹ ^ 8 * (w (R.val⁻¹ • q) * ‖frequencyPolynomial (compactSample R f hf).support
        (fun x => f (samplePoint R x)) (R.val⁻¹ • q)‖^2) := by
  rw [scaledDensity,sampledTransform_eq_polynomial R f hf,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem Spectrum.integrable_scaled (h : Spectrum G w) (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    Integrable (fun q => scaledDensity w R q * ‖sampledTransform (spacing R) f q‖^2) := by
  simp only [scaled_integrand w R f hf]
  have hi := h.integrable_polynomial (compactSample R f hf).support (fun x => f (samplePoint R x))
  exact (hi.comp_smul (inv_ne_zero R.property.ne')).const_mul _

theorem integral_scaled_eq (ht : IsTranslationInvariant ν) (hA : Spectrum (corr ν A) w)
    (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ σ, (R.val ^ (-(5 : ℝ)/2) * ∑ x ∈ (compactSample R f hf).support,
      f (samplePoint R x) * A (σ x))^2 ∂ν.toMeasure) =
      ∫ q, scaledDensity w R q * ‖sampledTransform (spacing R) f q‖^2 := by
  let S := (compactSample R f hf).support
  let c := fun x => f (samplePoint R x)
  let H (p : Point 2) := w p * ‖frequencyPolynomial S c p‖^2
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have he := Measure.integral_comp_inv_smul_of_nonneg volume H R.property.le
  rw [hd,smul_eq_mul] at he
  simp only [mul_pow,integral_const_mul,scaled_integrand w R f hf]
  rw [hA.integral_sq_sum ht S c]
  change (R.val ^ (-(5 : ℝ)/2))^2 * (∫ p, H p) =
    R.val⁻¹ ^ 8 * ∫ q, H (R.val⁻¹ • q)
  rw [he,← Real.rpow_mul_natCast R.property.le,
    show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg R.property.le,Real.rpow_natCast]
  have hp := R.property
  field_simp

theorem fluctuation_direction_eq_sum (ν : ProbabilityMeasure (SpinConfiguration N))
    (b : SpinSpace N) (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f))
    (σ : SpinConfiguration N) :
    fluctuation (magnetization ν) R σ (directionTest b f) =
      R.val ^ (-(5 : ℝ)/2) * ∑ x ∈ (compactSample R f hf).support,
        f (samplePoint R x) * probe ν b (σ x) := by
  rw [fluctuation_direction_eq_tsum,Finset.mul_sum]
  apply tsum_eq_sum
  intro x hx
  rw [← compactSample_apply R f hf x,Finsupp.notMem_support_iff.mp hx,zero_mul,mul_zero]

theorem integral_fluctuation_eq (ht : IsTranslationInvariant ν)
    (hA : Spectrum (corr ν (probe ν b)) w) (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    (∫ σ, (fluctuation (magnetization ν) R σ (directionTest b f))^2 ∂ν.toMeasure) =
      ∫ q, scaledDensity w R q * ‖sampledTransform (spacing R) f q‖^2 := by
  simp only [fluctuation_direction_eq_sum ν b R f hf]
  exact integral_scaled_eq ht hA R f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
