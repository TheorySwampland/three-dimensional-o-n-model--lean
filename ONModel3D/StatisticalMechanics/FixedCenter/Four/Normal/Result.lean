module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Polar
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Drift

/-! Lebesgue integrals in planar radius and normalized Haar phase.
The radial law includes the full Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_radial (g : ℝ → E) :
    (∫ r, g r ∂radial) = ∫ r in Ioi (0 : ℝ), (2 * Real.pi * r) • g r := by
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (2 * Real.pi * r)) := by fun_prop
  rw [radial, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' := mem_Ioi.mp hr
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem integral_polar_prod (f : ℂ → E) :
    (∫ z, f z) = ∫ p, f (polar p) ∂radial.prod XY.uniform := by
  by_cases hi : Integrable f
  · have hm := hi.aestronglyMeasurable
    rw [← polar_preserving.map_eq] at hm ⊢
    exact integral_map polar_preserving.measurable.aemeasurable hm
  rw [integral_undef hi]
  exact (integral_undef (mt (integrable_polar_iff f).mp hi)).symm

theorem integral_angular {f : ℂ → E} (hf : Integrable f) :
    (∫ z, f z) = ∫ r, ∫ u : Circle, f ((r:ℂ)*u) ∂XY.uniform ∂radial := by
  rw [integral_polar_prod f]
  exact integral_prod (f ∘ polar) ((integrable_polar_iff _).mpr hf)

theorem integral_polar {f : ℂ → E} (hf : Integrable f) :
    (∫ z, f z) = ∫ r in Ioi (0 : ℝ),
      (2 * Real.pi * r) • ∫ u : Circle, f ((r:ℂ)*u) ∂XY.uniform := by
  rw [integral_angular hf, integral_radial]

theorem integral_norm {g : ℝ → E} (hg : AEStronglyMeasurable g radial) :
    (∫ z : ℂ, g ‖z‖) = ∫ r in Ioi (0 : ℝ), (2 * Real.pi * r) • g r := by
  rw [← integral_radial]
  rw [← norm_preserving.map_eq] at hg ⊢
  exact (integral_map measurable_norm.aemeasurable hg).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
