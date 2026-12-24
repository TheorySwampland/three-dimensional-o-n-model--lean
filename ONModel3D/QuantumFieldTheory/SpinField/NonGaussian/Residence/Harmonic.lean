module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result

/-! Two unit charges in the same half-space give a real local observable.
The covariance of two such observables reads the four-point character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram Bridge
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open Critical (rotate)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

def harmonic (x y : Site) (σ : SpinConfiguration 2) : ℝ :=
  XY.re (XY.point (σ x) * XY.point (σ y))

theorem harmonic_diag (x : Site) : harmonic x x = Charge.realHarmonic x := by
  funext σ
  rw [harmonic, Charge.realHarmonic, sq]

theorem continuous_harmonic (x y : Site) : Continuous (harmonic x y) :=
  XY.continuous_re.comp ((XY.point.continuous.comp (continuous_apply x)).mul
    (XY.point.continuous.comp (continuous_apply y)))

theorem harmonic_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y : Site) :
    IsLocalL2 ν.toMeasure {x,y} (harmonic x y) := by
  have h := continuous_harmonic x y
  refine ⟨h.measurable,h.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  intro σ τ he
  rw [harmonic, harmonic, he x (by simp), he y (by simp)]

theorem point_rotate (z : Circle) (σ : SpinConfiguration 2) (x : Site) :
    XY.point (rotate (XY.spinMul z) σ x) = z * XY.point (σ x) :=
  XY.point_rotate z _

theorem harmonic_rotate (z : Circle) (x y : Site) (σ : SpinConfiguration 2) :
    harmonic x y (rotate (XY.spinMul z) σ) =
      XY.re ((z*z) * (XY.point (σ x) * XY.point (σ y))) := by
  rw [harmonic, point_rotate, point_rotate, mul_mul_mul_comm]

theorem harmonic_flip {z : Circle} (hz : z*z = -1) (x y : Site) (σ : SpinConfiguration 2) :
    harmonic x y (rotate (XY.spinMul z) σ) = -harmonic x y σ := by
  rw [harmonic_rotate,hz]
  simp [harmonic,XY.re,Circle.coe_neg]

theorem integral_harmonic (hν : IsFreeBoundaryState β ν) (x y : Site) :
    (∫ σ, harmonic x y σ ∂ν.toMeasure) = 0 := by
  obtain ⟨z,hz⟩ := XY.exists_square_root (-1)
  have he := (Threshold.reflected hν).2.1.integral_rotate (XY.spinMul z) (continuous_harmonic x y)
  simp only [harmonic_flip hz, integral_neg] at he
  linarith only [he]

theorem integral_harmonic_mul (hν : IsFreeBoundaryState β ν) (x y u v : Site) :
    (∫ σ, harmonic x y σ * harmonic u v σ ∂ν.toMeasure) = fourPoint ν x y u v / 2 := by
  let t : Circle := ⟨Complex.I,by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp⟩
  obtain ⟨z,hz⟩ := XY.exists_square_root t
  let s (a b : Site) (σ : SpinConfiguration 2) := XY.im (XY.point (σ a) * XY.point (σ b))
  have hi (a b : Site) : Continuous (s a b) :=
    XY.continuous_im.comp ((XY.point.continuous.comp (continuous_apply a)).mul
      (XY.point.continuous.comp (continuous_apply b)))
  have he (a b : Site) (σ : SpinConfiguration 2) :
      harmonic a b (rotate (XY.spinMul z) σ) = -s a b σ := by
    rw [harmonic_rotate,hz,XY.real_mul]
    simp [t,s,XY.re,XY.im]
  have hc := (continuous_harmonic x y).mul (continuous_harmonic u v)
  have h := (Threshold.reflected hν).2.1.integral_rotate (XY.spinMul z) hc
  simp only [Pi.mul_apply,he,neg_mul_neg] at h
  have hm : fourPoint ν x y u v = ∫ σ, (harmonic x y * harmonic u v) σ +
      (s x y * s u v) σ ∂ν.toMeasure := by
    simp only [fourPoint,XY.real_div,Pi.mul_apply,harmonic,s]
  rw [integral_add (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hi x y).mul (hi u v)).integrable_of_hasCompactSupport (.of_compactSpace _))] at hm
  simp only [Pi.mul_apply] at hm
  linarith only [h,hm]

theorem covariance_harmonic (hν : IsFreeBoundaryState β ν) (x y u v : Site) :
    covariance (harmonic x y) (harmonic u v) ν.toMeasure = fourPoint ν x y u v / 2 := by
  rw [covariance_eq_sub (harmonic_local ν x y).memLp (harmonic_local ν u v).memLp,
    integral_harmonic hν,zero_mul,sub_zero]
  exact integral_harmonic_mul hν _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
