module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Shell

/-! A uniform remainder on the fixed shell gives a small integrated
dilation flux. The same estimate applies at zero and at infinity,
without taking the limit of either individual contact coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical hiding cutoff
open Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Gap.Visitor (cutoff cutoff_smooth unitShell compact_unitShell)
open scoped Topology

def Small (T : ℝ → TwoTensor) (l : Filter ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ s in l, ∀ u ∈ unitShell, ∀ i j, |T s i j u| ≤ ε

private def weight (u : Point 2) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, |u j * fderiv ℝ cutoff u (Rotation.axis i)|

private theorem weight_integrable : IntegrableOn weight unitShell := by
  have hd (i : Fin 3) : Continuous fun u => fderiv ℝ cutoff u (Rotation.axis i) :=
    (cutoff_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have h : Continuous weight := by
    unfold weight
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).mul (hd i)).abs
  exact h.continuousOn.integrableOn_compact compact_unitShell

private theorem bound {T : TwoTensor} {ε : ℝ}
    (h : ∀ u ∈ unitShell, ∀ i j, |T i j u| ≤ ε) :
    ‖shell T‖ ≤ (∫ u in unitShell, weight u) * ε := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (weight_integrable.mul_const ε) ?_
  filter_upwards [ae_restrict_mem compact_unitShell.measurableSet] with u hu
  rw [Real.norm_eq_abs,density,weight,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h u hu i j) (abs_nonneg _)

theorem Small.limit {T : ℝ → TwoTensor} {l : Filter ℝ} (h : Small T l) :
    Tendsto (fun r => shell (T r)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := ∫ u in unitShell, weight u
  have hC : 0 < |C|+1 := by positivity
  have hr := div_pos he hC
  filter_upwards [h _ hr] with t ht
  rw [dist_zero_right]
  refine (bound ht).trans_lt ?_
  have hlt : C < |C|+1 := (le_abs_self _).trans_lt (lt_add_one _)
  exact (mul_lt_mul_of_pos_right hlt hr).trans_eq (mul_div_cancel₀ ε hC.ne')

def weighted (a b : ℝ) (T U : TwoTensor) : TwoTensor :=
  fun i j u => a * T i j u - b * U i j u

theorem shell_weighted {T U : TwoTensor} (a b : ℝ)
    (hT : IntegrableOn (density T) unitShell) (hU : IntegrableOn (density U) unitShell) :
    shell (weighted a b T U) = a * shell T - b * shell U := by
  have he (u : Point 2) : density (weighted a b T U) u = a * density T u - b * density U u := by
    simp only [density,weighted,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold shell
  simp_rw [he]
  rw [integral_sub (hT.const_mul a) (hU.const_mul b),integral_const_mul,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
