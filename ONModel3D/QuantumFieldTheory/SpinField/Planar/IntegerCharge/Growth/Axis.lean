module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Setup

/-! Match the complex phase in the statement to the circle coordinate
of the free-state Fourier estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

theorem phase_eq (s : Spin 2) : phase s = (XY.point s : ℂ) := by
  rw [phase, mul_comm Complex.I]
  rfl

theorem secondAmplitude_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    secondAmplitude ν = Qualification.amplitude ν := by
  funext R
  apply congrArg Real.sqrt
  unfold axis NonGaussian.Charge.axial NonGaussian.Charge.kernel
  apply integral_congr_ae
  filter_upwards with σ
  change (phase (σ 0) ^ 2 * conj (phase (σ (Pi.single 0 (R : ℤ))) ^ 2)).re = _
  rw [phase_eq, phase_eq, XY.re, div_pow, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Circle.coe_pow, Circle.coe_pow, ← Complex.conj_re
      ((XY.point (σ (Pi.single 0 (R : ℤ))) : ℂ) ^ 2 * _)]
  rw [map_mul, starRingEnd_self_apply, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
