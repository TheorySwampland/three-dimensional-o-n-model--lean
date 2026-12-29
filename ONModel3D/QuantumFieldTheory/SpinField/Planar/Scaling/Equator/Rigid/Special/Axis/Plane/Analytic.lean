module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Wave
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Holomorphy of the Laplace vectors with their actual power-law
reference norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open Filter MeasureTheory Spectral
open scoped Topology

variable {x q : ℝ} {z w : ℂ}

theorem difference (hz : 0 < z.re) (hw : z.re/2 < w.re) (hn : w ≠ z) (hx : 0 ≤ x) :
    ‖_root_.slope (fun y => point y x) z w - tangent z x‖^2 ≤
      4 * (x^2 * Real.exp (-(z.re*x))) := by
  let M := x * Real.exp (-(z.re/2*x))
  have hs : ‖_root_.slope (fun y => point y x) z w‖ ≤ M := by
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
    exact variation (half_le_self hz.le) hw.le hx
  have ht : ‖tangent z x‖ ≤ M := by
    rw [tangent_norm z hx]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hz.le) hx))) hx
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add hs ht)) 2).trans_eq ?_
  rw [← two_mul,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  unfold M
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,
    show -(z.re/2*x) + -(z.re/2*x) = -(z.re*x) by ring]

theorem deriv_wave (hq : 0 < q) (hz : 0 < z.re) :
    HasDerivAt (wave q) ((tangent_mem hq hz).toLp _) z := by
  have hu : ∀ᶠ w : ℂ in 𝓝[≠] z, z.re/2 < w.re :=
    (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (half_lt_self hz)
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto (f := fun w x => _root_.slope (fun y => point y x) z w)
    ?_ (tangent_mem hq hz).coeFn_toLp ((moment_integrable hq hz 2).const_mul 4) ?_ ?_
  · filter_upwards [hu] with w hw
    rw [slope_def_module]
    have hx := (Lp.coeFn_sub ..).trans
      ((wave_value hq ((half_pos hz).trans hw)).sub (wave_value hq hz))
    filter_upwards [Lp.coeFn_smul (w-z)⁻¹ (wave q w - wave q z),hx] with x h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,slope_def_module]
  · filter_upwards [hu,self_mem_nhdsWithin] with w hw hn
    exact (positive q).mono fun _ hx => difference hz hw hn hx.le
  exact .of_forall fun x => (point_deriv z x).tendsto_slope

theorem analytic (hq : 0 < q) :
    AnalyticOnNhd ℂ (wave q) {z : ℂ | 0 < z.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (deriv_wave hq hz).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
