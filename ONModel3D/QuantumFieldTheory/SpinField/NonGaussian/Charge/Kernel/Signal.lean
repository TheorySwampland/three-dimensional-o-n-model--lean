module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! A centered local observable with covariance K/2. The quarter turn
on the second harmonic comes from a square root in the spin circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical (rotate)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

def realHarmonic (x : Site) (σ : SpinConfiguration 2) : ℝ := XY.re (XY.point (σ x) ^ 2)

def imagHarmonic (x : Site) (σ : SpinConfiguration 2) : ℝ := XY.im (XY.point (σ x) ^ 2)

theorem continuous_realHarmonic (x : Site) : Continuous (realHarmonic x) :=
  XY.continuous_re.comp ((XY.point.continuous.comp (continuous_apply x)).pow 2)

theorem continuous_imagHarmonic (x : Site) : Continuous (imagHarmonic x) :=
  XY.continuous_im.comp ((XY.point.continuous.comp (continuous_apply x)).pow 2)

theorem realHarmonic_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) :
    IsLocalL2 ν.toMeasure {x} (realHarmonic x) := by
  have h := continuous_realHarmonic x
  exact ⟨h.measurable,h.memLp_of_hasCompactSupport (.of_compactSpace _),fun _ _ he =>
    congrArg (fun s : Spin 2 => XY.re (XY.point s ^ 2)) (he x rfl)⟩

private theorem realHarmonic_rotate (z : Circle) (x : Site) (σ : SpinConfiguration 2) :
    realHarmonic x (rotate (XY.spinMul z) σ) = XY.re ((z*z) * XY.point (σ x) ^ 2) := by
  change XY.re (XY.point (rotateSpin (XY.spinMul z) (σ x)) ^ 2) = _
  rw [XY.point_rotate,mul_pow,sq z]

theorem integral_realHarmonic (hν : IsFreeBoundaryState β ν) (x : Site) :
    (∫ σ, realHarmonic x σ ∂ν.toMeasure) = 0 := by
  obtain ⟨z,hz⟩ := XY.exists_square_root (-1)
  have he (σ : SpinConfiguration 2) :
      realHarmonic x (rotate (XY.spinMul z) σ) = -realHarmonic x σ := by
    rw [realHarmonic_rotate,hz]
    simp [realHarmonic,XY.re,Circle.coe_neg]
  have h := (Threshold.reflected hν).2.1.integral_rotate (XY.spinMul z) (continuous_realHarmonic x)
  simp only [he,integral_neg] at h
  linarith only [h]

theorem integral_realHarmonic_mul (hν : IsFreeBoundaryState β ν) (x y : Site) :
    (∫ σ, realHarmonic x σ * realHarmonic y σ ∂ν.toMeasure) = kernel ν (x-y) / 2 := by
  let u : Circle := ⟨Complex.I,by
    change Complex.I ∈ Metric.sphere (0 : ℂ) 1
    simp⟩
  obtain ⟨z,hz⟩ := XY.exists_square_root u
  have he (w : Site) (σ : SpinConfiguration 2) :
      realHarmonic w (rotate (XY.spinMul z) σ) = -imagHarmonic w σ := by
    rw [realHarmonic_rotate,hz,XY.real_mul]
    simp [u,imagHarmonic,XY.re,XY.im]
  have hr := (continuous_realHarmonic x).mul (continuous_realHarmonic y)
  have hi := (continuous_imagHarmonic x).mul (continuous_imagHarmonic y)
  have h := (Threshold.reflected hν).2.1.integral_rotate (XY.spinMul z) hr
  simp only [Pi.mul_apply,he,neg_mul_neg] at h
  have hk := integral_kernel hν x y
  simp only [div_pow,XY.real_div] at hk
  change (∫ σ, (realHarmonic x * realHarmonic y) σ + (imagHarmonic x * imagHarmonic y) σ
    ∂ν.toMeasure) = kernel ν (x-y) at hk
  rw [integral_add (hr.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _))] at hk
  simp only [Pi.mul_apply] at hk
  linarith only [hk,h]

theorem covariance_realHarmonic (hν : IsFreeBoundaryState β ν) (x y : Site) :
    covariance (realHarmonic x) (realHarmonic y) ν.toMeasure = kernel ν (x-y) / 2 := by
  rw [covariance_eq_sub (realHarmonic_local ν x).memLp (realHarmonic_local ν y).memLp,
    integral_realHarmonic hν,zero_mul,sub_zero]
  exact integral_realHarmonic_mul hν x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
