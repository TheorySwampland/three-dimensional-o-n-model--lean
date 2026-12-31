module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of the flux at infinity for a homogeneous field of degree one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge Decays)

open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (disc enlarge_gradient)

variable {T : Point 2 → Tensor} {d : ℝ}

private def cost (V : Point 2 → Point 2) (y : Point 2) : ℝ :=
  ∑ i, ∑ j, |fderiv ℝ disc y (QFTInfra.CFT.axis i) * V y j|

private theorem cost_integrable {V : Point 2 → Point 2} (hV : Continuous V) : Integrable (cost V) := by
  have hs : ContDiff ℝ ∞ ⇑disc := disc.contDiff
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).mul ((continuous_apply j).comp hV)).abs
  · refine HasCompactSupport.intro (disc.hasCompactSupport.fderiv ℝ).isCompact fun y hy => ?_
    simp [cost,image_eq_zero_of_notMem_tsupport hy]

private theorem scale (hd : 0 < d) (T : Point 2 → Tensor) {V : Point 2 → Point 2} (hv : ∀ d : ℝ, 0 < d → ∀ x, V (d • x) = d • V x) :
    charge T V (enlarge d) =
      d^3 * ∫ y, density (fun u => T (d • u)) V disc y := by
  let f (y : Point 2) := density T V (enlarge d) (d • y)
  have he := Measure.integral_comp_inv_smul_of_nonneg volume f hd.le
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [f,smul_inv_smul₀ hd.ne',hdim,smul_eq_mul] at he
  refine he.trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [density,Finset.mul_sum,enlarge_gradient hd,hv d hd,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem bound (hd : 0 < d) (V : Point 2 → Point 2) {B : ℝ}
    (h : ∀ y : Point 2, d ≤ ‖y‖ → ∀ i j, |T y i j| ≤ B) (y : Point 2) :
    ‖density (fun u => T (d • u)) V disc y‖ ≤ B * cost V y := by
  by_cases hy : ‖y‖ < 1
  · have he : fderiv ℝ disc y = 0 := by
      have ho : ⇑disc =ᶠ[𝓝 y] fun _ => 1 :=
        disc.eventuallyEq_one_of_mem_ball (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hy))
      rw [ho.fderiv_eq,fderiv_const_apply]
    simp [density,cost,he]
  have hh : d ≤ ‖d • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    exact le_mul_of_one_le_right hd.le (not_lt.mp hy)
  rw [Real.norm_eq_abs]
  simp only [density,cost,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ hh i j) (abs_nonneg _)

theorem linear_limit (h : Selection.Network.Eliminate.Origin.Cap.Traction.Flux.Decays T) {V : Point 2 → Point 2} (hV : Continuous V)
    (hv : ∀ d : ℝ, 0 < d → ∀ x, V (d • x) = d • V x) :
    Tendsto (fun d => charge T V (enlarge d)) atTop (𝓝 0) := by
  obtain ⟨D,g,_,hg,ht⟩ := h
  have hd := (tendsto_rpow_neg_atTop (by linarith : 0 < g)).const_mul (D * ∫ y, cost V y)
  rw [mul_zero] at hd
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with d h₁ h₂
  rw [scale h₂ T hv,norm_mul,Real.norm_of_nonneg (pow_nonneg h₂.le _)]
  have hi := norm_integral_le_of_norm_le
    ((cost_integrable hV).const_mul (D * d^(-g) * d^(-(3:ℝ)))) (.of_forall (bound h₂ V h₁))
  refine (mul_le_mul_of_nonneg_left hi (pow_nonneg h₂.le 3)).trans_eq ?_
  rw [integral_const_mul]
  conv_rhs => rw [show -g = 3 + -g + -(3:ℝ) by ring,
    Real.rpow_add h₂,Real.rpow_add h₂,Real.rpow_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation
end
