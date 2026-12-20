module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp

/-! Gaussian linearization of the square exponential in continuity/quenched.md,
lines 66–71. Factor the product Gaussian integral, then use the resulting
continuous square exponential to justify the change of integration order. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory ProbabilityTheory

variable {I : Type*} [Fintype I] {t : ℝ}

private theorem linearize_prod (t : ℝ) (z g : I → ℝ) :
    Real.exp (Real.sqrt (2*t) * ∑ i, g i * z i) =
      ∏ i, Real.exp (Real.sqrt (2*t) * z i * g i) := by
  rw [Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => congrArg Real.exp (by ring)

theorem integrable_linearize (t : ℝ) (z : I → ℝ) :
    Integrable (fun g : I → ℝ => Real.exp (Real.sqrt (2*t) * ∑ i, g i * z i))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  simp_rw [linearize_prod]
  exact Integrable.fintype_prod (f := fun i x => Real.exp (Real.sqrt (2*t) * z i * x))
    (fun i => integrable_exp_mul_gaussianReal _)

theorem integral_linearize (ht : 0 ≤ t) (z : I → ℝ) :
    (∫ g : I → ℝ, Real.exp (Real.sqrt (2*t) * ∑ i, g i * z i)
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) = Real.exp (t * ∑ i, (z i)^2) := by
  simp_rw [linearize_prod]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (Real.sqrt (2*t) * z i * x)),
    Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  change mgf (fun x : ℝ => x) (gaussianReal 0 1) (Real.sqrt (2*t) * z i) = _
  rw [mgf_fun_id_gaussianReal]
  refine congrArg Real.exp ?_
  rw [zero_mul,zero_add,NNReal.coe_one,one_mul,mul_pow,Real.sq_sqrt (by positivity)]
  ring

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {Z : I → Ω → ℝ}

theorem integrable_linearize_prod (ht : 0 ≤ t) (hZ : ∀ i, Continuous (Z i)) :
    Integrable (fun p : Ω × (I → ℝ) =>
      Real.exp (Real.sqrt (2*t) * ∑ i, p.2 i * Z i p.1))
      (μ.prod (Measure.pi (fun _ : I => gaussianReal 0 1))) := by
  have hm (i) := (hZ i).measurable
  refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun x => integrable_linearize t (fun i => Z i x)
  · have hc : Continuous (fun x => Real.exp (t * ∑ i, (Z i x)^2)) :=
      ((continuous_finsetSum _ fun i _ => (hZ i).pow 2).const_mul t).rexp
    refine (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (integral_linearize ht (fun i => Z i x)).symm

theorem integrable_linearize_average (ht : 0 ≤ t) (hZ : ∀ i, Continuous (Z i)) :
    Integrable (fun g : I → ℝ => ∫ x, Real.exp (Real.sqrt (2*t) * ∑ i, g i * Z i x) ∂μ)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
  (integrable_linearize_prod μ ht hZ).integral_prod_right

theorem integral_linearize_average (ht : 0 ≤ t) (hZ : ∀ i, Continuous (Z i)) :
    (∫ x, Real.exp (t * ∑ i, (Z i x)^2) ∂μ) =
      ∫ g : I → ℝ, (∫ x, Real.exp (Real.sqrt (2*t) * ∑ i, g i * Z i x) ∂μ)
        ∂Measure.pi (fun _ : I => gaussianReal 0 1) := by
  refine Eq.trans ?_ (integral_integral_swap
    (f := fun (x : Ω) (g : I → ℝ) => Real.exp (Real.sqrt (2*t) * ∑ i, g i * Z i x))
    (integrable_linearize_prod μ ht hZ))
  exact integral_congr_ae (ae_of_all _ fun x => (integral_linearize ht (fun i => Z i x)).symm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
