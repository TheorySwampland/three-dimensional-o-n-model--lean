module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Continuous positive densities of one-site marginals and their
restrictions, ising-ii/random.md, lines 101–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X]

structure Density (μ : Measure X) where
  val : X → ℝ
  continuous : Continuous val
  pos : ∀ x, 0 < val x
  total : (∫ x, val x ∂μ) = 1

namespace Density

variable [BorelSpace X] [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (D : Density μ)

def law : ProbabilityMeasure X :=
  ⟨μ.withDensity (fun x => ENNReal.ofReal (D.val x)), by
    constructor
    have hi : Integrable D.val μ :=
      D.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (D.pos x).le),
      D.total, ENNReal.ofReal_one]⟩

theorem restrict (G : Set X) (F : X → ℝ) :
    (∫ x in G, F x ∂D.law.toMeasure) = ∫ x in G, D.val x * F x ∂μ := by
  rw [law, ProbabilityMeasure.coe_mk,
    setIntegral_withDensity_eq_setIntegral_toReal_smul' G
      D.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (D.pos _).le, smul_eq_mul]

theorem integral (F : X → ℝ) :
    (∫ x, F x ∂D.law.toMeasure) = ∫ x, D.val x * F x ∂μ := by
  simpa only [Measure.restrict_univ] using D.restrict Set.univ F

theorem mass (G : Set X) : D.law.toMeasure.real G = ∫ x in G, D.val x ∂μ := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using D.restrict G (fun _ => 1)

end Density
end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
end
