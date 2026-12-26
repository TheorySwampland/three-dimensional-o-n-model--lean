module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Exponential
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.JointLimit

/-! On each disc the two Euler factors have a common exponential
majorant. Their convergence allows the complex source to vary
simultaneously with the order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Filter
open scoped Topology ComplexConjugate
open NonGaussian.LeeYang.Tilt (power_bound)
open StatisticalMechanics.PhaseDiagram.Decay.Graph.Source (power_error)

theorem euler_bound (k : ℕ) (x y : ℂ) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖(1 + z / k * x) ^ k * (1 + z / k * conj y) ^ k‖ ≤
      Real.exp (r * (‖x‖ + ‖y‖)) := by
  rw [norm_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine (mul_le_mul (power_bound _ k) (power_bound _ k) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, norm_mul, norm_mul, Complex.norm_conj, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (by positivity))

private theorem factor_tendsto (z x : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (1 + p.2 / p.1 * x) ^ p.1) (atTop ×ˢ 𝓝 z)
      (𝓝 (Complex.exp (z * x))) := by
  have hx : Tendsto (fun p : ℕ × ℂ => p.2 * x) (atTop ×ˢ 𝓝 z) (𝓝 (z * x)) :=
    tendsto_snd.mul_const x
  have hi : Tendsto (fun p : ℕ × ℂ => (p.1 : ℝ)⁻¹) (atTop ×ˢ 𝓝 z) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp tendsto_fst
  have hd : Tendsto (fun p : ℕ × ℂ =>
      (1 + p.2 / p.1 * x) ^ p.1 - Complex.exp (p.2 * x)) (atTop ×ˢ 𝓝 z) (𝓝 0) := by
    have hb := ((hx.norm.pow 2).mul (Real.continuous_exp.tendsto _ |>.comp hx.norm)).mul hi
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hp
    rw [div_mul_eq_mul_div]
    exact (power_error (p.2 * x) hp).trans_eq (div_eq_mul_inv ..)
  simpa using hd.add hx.cexp

theorem euler_tendsto (z x y : ℂ) :
    Tendsto (fun p : ℕ × ℂ =>
      (1 + p.2 / p.1 * x) ^ p.1 * (1 + p.2 / p.1 * conj y) ^ p.1)
      (atTop ×ˢ 𝓝 z) (𝓝 (Complex.exp (z * (x + conj y)))) := by
  rw [mul_add, Complex.exp_add]
  exact (factor_tendsto z x).mul (factor_tendsto z (conj y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
