module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedMixing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedProjection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Dynamics.Ergodic.Extreme

/-! On any invariant event of an extension, the distribution of the red
factor is its original law scaled by the probability of the event. No
independence of the event and the joint system is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY
namespace Current

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {β : ℝ} {a : Site} {f : Ω → Ω} {r : Ω → Counts} {s : Set Ω}

theorem red_restrict_map (hβ : 0 ≤ β) (ha : a ≠ 0)
    (hf : MeasurePreserving f μ μ) (hr : MeasurePreserving r μ (limitLaw .red hβ).toMeasure)
    (hc : shiftCounts a ∘ r =ᵐ[μ] r ∘ f) (hs : MeasurableSet s) (hi : f ⁻¹' s =ᵐ[μ] s) :
    (μ.restrict s).map r = μ s • (limitLaw .red hβ).toMeasure := by
  have hp := restrict_map_preserving hf (measurable_shiftCounts a) hr.measurable hc hs hi
  obtain ⟨c,h⟩ := (red_ergodic hβ ha).eq_smul_of_absolutelyContinuous hp (restrict_map_ac hr s)
  have he := congrArg (fun ρ : Measure Counts => ρ Set.univ) h
  change (μ.restrict s).map r Set.univ = (c • (limitLaw .red hβ).toMeasure) Set.univ at he
  rw [Measure.map_apply hr.measurable MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ,smul_apply,smul_eq_mul,measure_univ,mul_one] at he
  rw [he]
  exact h

theorem red_indicator_condExp (hβ : 0 ≤ β) (ha : a ≠ 0)
    (hf : MeasurePreserving f μ μ) (hr : MeasurePreserving r μ (limitLaw .red hβ).toMeasure)
    (hc : shiftCounts a ∘ r =ᵐ[μ] r ∘ f) (hs : MeasurableSet s) (hi : f ⁻¹' s =ᵐ[μ] s) :
    μ[s.indicator (1 : Ω → ℝ) | MeasurableSpace.comap r inferInstance] =ᵐ[μ]
      fun _ => μ.real s := by
  have hmap := red_restrict_map hβ ha hf hr hc hs hi
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hr.measurable.comap_le
    ((integrable_const _).indicator hs) (fun _ _ _ => (integrable_const _).integrableOn)
    ?_ stronglyMeasurable_const.aestronglyMeasurable
  rintro _ ⟨t,ht,rfl⟩ _
  have he : (μ.restrict s).real (r ⁻¹' t) =
      μ.real s * (limitLaw .red hβ).toMeasure.real t := by
    rw [← map_measureReal_apply hr.measurable ht,hmap,measureReal_ennreal_smul_apply]
    rfl
  rw [setIntegral_const,smul_eq_mul,integral_indicator_one hs,measureReal_restrict_apply hs,
    Set.inter_comm,← measureReal_restrict_apply (hr.measurable ht),he,
    hr.measureReal_preimage ht.nullMeasurableSet,mul_comm]

theorem red_setIntegral (hβ : 0 ≤ β) (ha : a ≠ 0)
    (hf : MeasurePreserving f μ μ) (hr : MeasurePreserving r μ (limitLaw .red hβ).toMeasure)
    (hc : shiftCounts a ∘ r =ᵐ[μ] r ∘ f) (hs : MeasurableSet s) (hi : f ⁻¹' s =ᵐ[μ] s)
    {F : Counts → ℝ} (hF : Measurable F) :
    (∫ ω in s, F (r ω) ∂μ) = μ.real s * ∫ m, F m ∂(limitLaw .red hβ).toMeasure := by
  rw [← integral_map hr.measurable.aemeasurable hF.aestronglyMeasurable,
    red_restrict_map hβ ha hf hr hc hs hi,integral_smul_measure,smul_eq_mul]
  rfl

theorem red_setIntegral_count (hβ : 0 ≤ β) (ha : a ≠ 0)
    (hf : MeasurePreserving f μ μ) (hr : MeasurePreserving r μ (limitLaw .red hβ).toMeasure)
    (hc : shiftCounts a ∘ r =ᵐ[μ] r ∘ f) (hs : MeasurableSet s) (hi : f ⁻¹' s =ᵐ[μ] s)
    (e : LatticeBond) :
    (∫ ω in s, (count (r ω) e : ℝ) ∂μ) =
      μ.real s * (β * readings (plusState β) (bondValue 2 e)) := by
  have hm : Measurable fun m : Counts => (count m e : ℝ) := by
    unfold count
    fun_prop
  rw [red_setIntegral hβ ha hf hr hc hs hi hm,(limitLaw_count .red hβ e).2]
  rfl

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
