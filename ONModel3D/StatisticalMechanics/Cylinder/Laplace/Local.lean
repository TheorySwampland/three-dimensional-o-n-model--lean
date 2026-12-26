module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Weight
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Gaussian limit of the rescaled density on the cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open Rotor Chart Filter MeasureTheory Direction
open FixedCenter.Large.Radial (area area_pos)
open scoped Topology

variable {N : ℕ+}

theorem height_limit (a : Field N) :
    Tendsto (fun t : ℝ => height ((Real.sqrt t)⁻¹ • a)) atTop (𝓝 1) := by
  have hs : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹ • a) atTop (𝓝 0) := by
    simpa only [zero_smul,Pi.inv_apply] using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.smul_const a
  rw [← height_zero N]
  exact ((continuous_height N).tendsto _).comp hs

theorem scaled_limit (a : Field N) :
    Tendsto (fun t : ℝ => scaled t a) atTop
      (𝓝 (Real.exp (-(1/2) * quadratic a))) := by
  have h := height_limit a
  have he := (((h.pow 2).div (h.const_add 1) (by norm_num)).neg.mul_const (quadratic a)).rexp
  have hu := (h.pow N.val).mul he
  rw [one_pow,one_mul,one_pow,show (1:ℝ)+1 = 2 by norm_num] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually (lt_mem_nhds
    (show (1:ℝ)/2 < 1 by norm_num))] with t ht hh
  have ha : (Real.sqrt t)⁻¹ • a ∈ patch N := hh.le
  rw [scaled,density,Set.indicator_of_mem ha,exponent ht,Pi.div_apply]

theorem integral_limit (N : ℕ+) :
    Tendsto (fun t : ℝ => ∫ a : Field N, scaled t a) atTop
      (𝓝 (area N * Shape.cN N)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ => scaled (N := N) t)
    (f := fun a : Field N => Real.exp (-(1/2) * quadratic a))
    (fun a => Real.exp (-(1/8) * quadratic a))
    (Eventually.of_forall fun t => (measurable_scaled N t).aestronglyMeasurable)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => ae_of_all _ (scaled_le ht))
    (Chart.integrable_gaussian N (by norm_num : (0:ℝ) < 1/8))
    (ae_of_all _ scaled_limit)
  unfold quadratic at h
  rw [Chart.integral_gaussian N (by norm_num : (0:ℝ) < 1/2),
    show Real.pi / (1/2) = 2 * Real.pi by ring,← area_mul_cN] at h
  exact h

theorem cap_limit (N : ℕ+) :
    Tendsto (fun t : ℝ => t ^ Shape.d N *
      (∫ x in cap N, angular t (north N) x ∂sphereLaw N)) atTop (𝓝 (Shape.cN N)) := by
  have h := (integral_limit N).div_const (area N)
  rw [mul_div_cancel_left₀ _ area_pos.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [integral_scaled N ht,mul_div_cancel_left₀ _ area_pos.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
