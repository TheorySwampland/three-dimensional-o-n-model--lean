module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Definition

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Relative entropy of two positive densities on a common reference space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

open InformationTheory
open scoped ENNReal

variable {E Y : Type} [MeasurableSpace E] [MeasurableSpace Y]

theorem map_density {ν : Measure E} {μ : Measure Y} {e : E ≃ᵐ Y}
    (he : MeasurePreserving e ν μ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (ν.withDensity f).map e = μ.withDensity (fun y => f (e.symm y)) := by
  have hm : Measurable (fun a => f (e.symm a)) := hf.comp e.symm.measurable
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    ← he.map_eq, lintegral_map (hm.indicator hs) e.measurable]
  refine lintegral_congr fun x => ?_
  by_cases h : e x ∈ s <;> simp [Set.indicator, h]

theorem klDiv_ratio {P Q R : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ y, 0 < f y) (hg₀ : ∀ y, 0 < g y)
    (hp : P = R.withDensity (fun y => ENNReal.ofReal (f y)))
    (hq : Q = R.withDensity (fun y => ENNReal.ofReal (g y)))
    {ν : Measure E} {u : E → Y} (hu : MeasurePreserving u ν P)
    (hi : Integrable (fun x => Real.log (f (u x) / g (u x))) ν) :
    klDiv P Q = ENNReal.ofReal (∫ x, Real.log (f (u x) / g (u x)) ∂ν) := by
  let w := fun y => ENNReal.ofReal (f y / g y)
  have hw : Measurable w := (hf.div hg).ennreal_ofReal
  have he : P = Q.withDensity w := by
    rw [hp, hq, ← withDensity_mul R hg.ennreal_ofReal hw]
    refine congrArg (Measure.withDensity R) (funext fun y => ?_)
    rw [Pi.mul_apply, show w y = ENNReal.ofReal (f y / g y) from rfl,
      ← ENNReal.ofReal_mul (hg₀ y).le, mul_div_cancel₀ _ (hg₀ y).ne']
  have hPQ : P ≪ Q := he.symm ▸ withDensity_absolutelyContinuous _ _
  have hr := Measure.rnDeriv_withDensity Q hw
  rw [← he] at hr
  let L := fun y => Real.log (f y / g y)
  have hl : Measurable L := (hf.div hg).log
  have heq : llr P Q =ᵐ[P] L := by
    filter_upwards [hPQ.ae_le hr] with y hy
    rw [llr, hy, show w y = ENNReal.ofReal (f y / g y) from rfl,
      ENNReal.toReal_ofReal (div_pos (hf₀ y) (hg₀ y)).le]
  have hj : Integrable L (ν.map u) :=
    (integrable_map_measure hl.aestronglyMeasurable hu.aemeasurable).mpr hi
  rw [hu.map_eq] at hj
  have ht := integral_map hu.aemeasurable (f := L) hl.aestronglyMeasurable
  rw [hu.map_eq] at ht
  rw [klDiv_of_ac_of_integrable hPQ (hj.congr heq.symm), probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae heq, ht]

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
