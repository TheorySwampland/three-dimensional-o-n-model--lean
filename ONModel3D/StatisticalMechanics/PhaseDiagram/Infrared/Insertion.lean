module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Two steps in transferring a periodic insertion bound. First expand
over subsets of the translated observables. After the logarithmic
comparison, take the first-order limit at zero by dominated convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- A common product bound for each subset controls the full insertion.
The empty subset is included. -/
theorem integral_prod_one_add_le (ν : Measure X) [IsProbabilityMeasure ν]
    {I : Type*} [Fintype I] (D : I → X → ℝ) (hD : ∀ i, Continuous (D i))
    {b : ℝ} (h : ∀ S : Finset I, (∫ x, ∏ i ∈ S, D i x ∂ν) ≤ b ^ S.card)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ∏ i, (1 + t * D i x) ∂ν) ≤ (1 + t * b) ^ Fintype.card I := by
  have hi (S : Finset I) : Integrable (fun x => ∏ i ∈ S, D i x) ν :=
    (continuous_finsetProd S fun i _ => hD i).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hb := Finset.prod_one_add (f := fun _ : I => t * b) Finset.univ
  simp only [Finset.prod_const,Finset.card_univ,mul_pow] at hb
  simp_rw [Finset.prod_one_add,Finset.prod_mul_distrib,Finset.prod_const]
  rw [integral_finsetSum _ (fun S _ => (hi S).const_mul (t ^ S.card)),hb]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h S) (pow_nonneg ht _)

private theorem mul_log_le {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    r * Real.log (1 + d / r) ≤ d := by
  have h := Real.log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hd hr.le))
  rw [add_sub_cancel_left] at h
  exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')

/-- Write the insertion strength as `1 / r`. The rescaled logarithm is
bounded between zero and the original observable. -/
theorem tendsto_integral_mul_log_one_add_div (μ : Measure X) [IsFiniteMeasure μ]
    (D : X → ℝ) (hD : Continuous D) (h0 : ∀ x, 0 ≤ D x) :
    Tendsto (fun r : ℝ => ∫ x, r * Real.log (1 + D x / r) ∂μ)
      atTop (𝓝 (∫ x, D x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence D ?_ ?_
    (hD.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun x => Real.tendsto_mul_log_one_add_div_atTop (D x))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hc : Continuous fun x => Real.log (1 + D x / r) :=
      (continuous_const.add (hD.div_const r)).log fun x =>
        (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (h0 x) hr.le)).ne'
    exact (continuous_const.mul hc).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine ae_of_all _ fun x => ?_
    have hn : 0 ≤ Real.log (1 + D x / r) :=
      Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (h0 x) hr.le))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hn)]
    exact mul_log_le hr (h0 x)

theorem integral_le_of_log_one_add (μ : Measure X) [IsProbabilityMeasure μ]
    (D : X → ℝ) (hD : Continuous D) (h0 : ∀ x, 0 ≤ D x) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → (∫ x, Real.log (1 + t * D x) ∂μ) ≤ Real.log (1 + t * b)) :
    (∫ x, D x ∂μ) ≤ b := by
  apply le_of_tendsto (tendsto_integral_mul_log_one_add_div μ D hD h0)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hc := h r⁻¹ (inv_pos.mpr hr)
  simp only [← div_eq_inv_mul] at hc
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hc hr.le).trans (mul_log_le hr hb)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
