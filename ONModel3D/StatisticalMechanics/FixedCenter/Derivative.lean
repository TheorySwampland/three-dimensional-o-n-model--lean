module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Association
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Increasing an axial field as in os/vector/endpoint.md, lines 77, 88 and
111–129. The derivative is the covariance in the tilted law. For a sum of
fields it suffices to test each summand in that same law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory ProbabilityTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial (Positive)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {H F : X → ℝ}

private theorem integrable_exp_mul (hH : Continuous H) (t : ℝ) :
    Integrable (fun x => Real.exp (t * H x)) μ :=
  (hH.const_mul t).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem hasDerivAt_tilted_integral (hH : Continuous H) (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, F x ∂μ.tilted (fun x => s * H x))
      (covariance F H (μ.tilted (fun x => t * H x))) t := by
  have hi := integrable_exp_mul μ hH t
  let _ : IsProbabilityMeasure (μ.tilted (fun x => t * H x)) := isProbabilityMeasure_tilted hi
  have hZ := (integral_exp_pos hi).ne'
  have hn : HasDerivAt (fun s : ℝ => ∫ x, F x * Real.exp (s * H x) ∂μ)
      (∫ x, F x * H x * Real.exp (t * H x) ∂μ) t := by
    simpa only [ContinuousMap.coe_mk, mul_assoc, mul_left_comm (H _)] using
      PhaseDiagram.Laplace.hasDerivAt_integral μ ⟨F, hF⟩ ⟨H, hH⟩ t
  have hd : HasDerivAt (fun s : ℝ => ∫ x, Real.exp (s * H x) ∂μ)
      (∫ x, H x * Real.exp (t * H x) ∂μ) t := by
    simpa only [ContinuousMap.coe_mk, one_mul] using
      PhaseDiagram.Laplace.hasDerivAt_integral μ ⟨fun _ => 1, continuous_const⟩ ⟨H, hH⟩ t
  rw [covariance_eq_sub (hF.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hH.memLp_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div (Real.exp _), Pi.mul_apply,
    mul_comm (Real.exp _), integral_div]
  refine (hn.fun_div hd hZ).congr_deriv ?_
  rw [sq, sub_div, mul_div_mul_right _ _ hZ, div_mul_div_comm]

private theorem monotone_of_covariance (hH : Continuous H) (hF : Continuous F)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ covariance F H (μ.tilted (fun x => t * H x))) :
    MonotoneOn (fun t : ℝ => ∫ x, F x ∂μ.tilted (fun x => t * H x)) (Set.Ici 0) := by
  have hd := hasDerivAt_tilted_integral μ hH hF
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => hp t (interior_subset ht))

theorem monotone_tilted_of_positive (hH : Continuous H) (hF : Continuous F)
    (hp : ∀ t : ℝ, 0 ≤ t → Positive (μ.tilted (fun x => t * H x)) 1 F H) :
    MonotoneOn (fun t : ℝ => ∫ x, F x ∂μ.tilted (fun x => t * H x)) (Set.Ici 0) := by
  refine monotone_of_covariance μ hH hF fun t ht => ?_
  let _ : IsProbabilityMeasure (μ.tilted (fun x => t * H x)) :=
    isProbabilityMeasure_tilted (integrable_exp_mul μ hH t)
  exact (hp t ht).cov_nonneg hF hH

theorem monotone_tilted_sum_of_positive {ι : Type*} (s : Finset ι) {H : ι → X → ℝ}
    (hH : ∀ j ∈ s, Continuous (H j)) (hF : Continuous F)
    (hp : ∀ t : ℝ, 0 ≤ t → ∀ j ∈ s,
      Positive (μ.tilted (fun x => t * ∑ k ∈ s, H k x)) 1 F (H j)) :
    MonotoneOn (fun t : ℝ => ∫ x, F x ∂μ.tilted (fun x => t * ∑ k ∈ s, H k x))
      (Set.Ici 0) := by
  have hc : Continuous (fun x => ∑ k ∈ s, H k x) := continuous_finsetSum s hH
  refine monotone_of_covariance μ hc hF fun t ht => ?_
  let _ : IsProbabilityMeasure (μ.tilted (fun x => t * ∑ k ∈ s, H k x)) :=
    isProbabilityMeasure_tilted (integrable_exp_mul μ hc t)
  rw [covariance_fun_sum_right' (X := H)
    (fun j hj => (hH j hj).memLp_of_hasCompactSupport (.of_compactSpace _))
    (hF.memLp_of_hasCompactSupport (.of_compactSpace _))]
  exact Finset.sum_nonneg fun j hj => (hp t ht j hj).cov_nonneg hF (hH j hj)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
