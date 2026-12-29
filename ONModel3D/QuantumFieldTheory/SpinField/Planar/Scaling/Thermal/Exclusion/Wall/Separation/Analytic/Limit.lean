module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Insertion
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Differentiate the insertion at a fixed candidate center.
Measurability of the new integrand follows from difference quotients,
so no separate regularity of a higher Ward derivative is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory
open Delete.Exterior.Packing (History Admits Active sites)
open scoped Classical Topology

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {ν : Measure E} {c δ r t : ℝ} {K : Coefficients E J} {F : Readout E J}
    {s : Slots E J} {d : Fin 3} {k : ℕ}

theorem Layer.insertion_deriv (hl : Layer ν c r K F)
    (hs : History c s) (ha : Active ν c δ s (K s d)) (k : ℕ) :
    ∀ᵐ y ∂ν, ∀ t ∈ Metric.ball (0:ℝ) r,
      HasDerivAt (fun u => insertion K F s k d u y)
        (insertion K (next F) s k d t y) t := by
  filter_upwards [ha] with y hy t ht
  by_cases h : Admits c (sites s) y
  · unfold insertion
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact ((hl.step ((y,j)::s) ⟨hs,h⟩ (k+d.val) t ht).differentiableAt.hasDerivAt).const_mul _
  simp only [insertion,hy.2 h,zero_mul,Finset.sum_const_zero]
  exact hasDerivAt_const _ _

theorem Layer.insertion_measured (hl : Layer ν c r K F)
    (hs : History c s) (ha : Active ν c δ s (K s d)) (k : ℕ)
    (ht : t ∈ Metric.ball (0:ℝ) r) :
    AEStronglyMeasurable (insertion K (next F) s k d t) ν := by
  let f := insertion K F s k d
  let v (u : ℝ) (y : E) := if u ∈ Metric.ball (0:ℝ) r then
    (u-t)⁻¹ • (f u y - f t y) else 0
  have hm (u) : AEStronglyMeasurable (v u) ν := by
    by_cases hu : u ∈ Metric.ball (0:ℝ) r
    · simp only [v,ite_eq_left hu]
      exact ((hl.measured s hs k d u hu).sub (hl.measured s hs k d t ht)).const_smul (u-t)⁻¹
    simp only [v,ite_eq_right hu]
    exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t) hm ?_
  filter_upwards [hl.insertion_deriv hs ha k] with y hy
  refine (hy t ht).tendsto_slope.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds ht)] with u hu
  simp only [slope_def_module,v,ite_eq_left hu,f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
