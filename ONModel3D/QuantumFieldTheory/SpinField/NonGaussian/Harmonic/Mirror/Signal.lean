module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Two
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Signal

/-! The real component of a charge with one auxiliary negative leg. A coincident tip gives the ordinary signal. Global turns identify the covariance with half of the complex correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram ProbabilityTheory
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open Critical (rotate)

def character (x u : Site) := evaluation x ^ 2 / evaluation u
def phase (x u : Site) (σ : SpinConfiguration 2) := XY.point (σ x) ^ 2 / XY.point (σ u)
def signal (x u : Site) (σ : SpinConfiguration 2) := XY.re (phase x u σ)

theorem character_same (x : Site) : character x x = evaluation x := by simp [character,sq]

theorem phase_same (x : Site) (σ : SpinConfiguration 2) : phase x x σ = XY.point (σ x) := by
  simp [phase,sq]

theorem continuous_phase (x u : Site) : Continuous (phase x u) :=
  ((XY.point.continuous.comp (continuous_apply x)).pow 2).div'
    (XY.point.continuous.comp (continuous_apply u))

theorem continuous_signal (x u : Site) : Continuous (signal x u) :=
  XY.continuous_re.comp (continuous_phase x u)

theorem square (ν : ProbabilityMeasure (SpinConfiguration 2)) (x u : Site) :
    MemLp (signal x u) 2 ν.toMeasure :=
  (continuous_signal ..).memLp_of_hasCompactSupport (.of_compactSpace _)

theorem phase_turn (z : Circle) (x u : Site) (σ : SpinConfiguration 2) :
    phase x u (rotate (XY.spinMul z) σ) = z * phase x u σ := by
  change XY.point (rotateSpin (XY.spinMul z) (σ x)) ^ 2 /
    XY.point (rotateSpin (XY.spinMul z) (σ u)) = _
  rw [XY.point_rotate,XY.point_rotate,mul_pow,← div_mul_div_comm]
  simp [sq,phase]

theorem centered (hν : IsFreeBoundaryState betaChi ν) (x u : Site) :
    (∫ σ, signal x u σ ∂ν.toMeasure) = 0 := by
  have ht := (reflected hν).2.1.integral_rotate (XY.spinMul (-1)) (continuous_signal x u)
  have he (σ : SpinConfiguration 2) : signal x u (rotate (XY.spinMul (-1)) σ) = - signal x u σ := by
    rw [signal,phase_turn]
    simp [signal,XY.re,Circle.coe_neg]
  simp only [he,integral_neg] at ht
  linarith only [ht]

theorem pair (hν : IsFreeBoundaryState betaChi ν) (x u y v : Site) :
    covariance (signal x u) (signal y v) ν.toMeasure =
      corr ν (character x u / character y v) / 2 := by
  let z : Circle := ⟨Complex.I,by change Complex.I ∈ Metric.sphere (0:ℂ) 1; simp⟩
  have ht (a b : Site) (σ : SpinConfiguration 2) :
      signal a b (rotate (XY.spinMul z) σ) = -XY.im (phase a b σ) := by
    rw [signal,phase_turn,XY.real_mul]
    simp [z,XY.re,XY.im]
  have hr := (continuous_signal x u).mul (continuous_signal y v)
  have hi := (XY.continuous_im.comp (continuous_phase x u)).mul
    (XY.continuous_im.comp (continuous_phase y v))
  have h := (reflected hν).2.1.integral_rotate (XY.spinMul z) hr
  simp only [Pi.mul_apply,ht,neg_mul_neg] at h
  rw [covariance_eq_sub (square ν x u) (square ν y v),centered hν,zero_mul,sub_zero]
  change _ = (∫ σ, XY.re (phase x u σ / phase y v σ) ∂ν.toMeasure)/2
  simp only [XY.real_div]
  change _ = (∫ σ, (signal x u * signal y v) σ +
    (XY.im ∘ phase x u * XY.im ∘ phase y v) σ ∂ν.toMeasure) / 2
  rw [integral_add (hr.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [Pi.mul_apply,Function.comp_apply]
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
