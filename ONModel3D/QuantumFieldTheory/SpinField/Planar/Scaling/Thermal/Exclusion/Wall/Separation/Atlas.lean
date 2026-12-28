module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The full three-dimensional magnetic field is read by a single
compact record of bounded Hermite coordinates. Every bounded
continuous field observable is approximable in the probability
law by a continuous function of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Critical MeasureTheory OrderedPhase
open scoped BoundedContinuousFunction Real

abbrev Atlas := Fin 2 × ℕ → Set.Icc (-(π/2) : ℝ) (π/2)

def chart (ω : Field 2) : Atlas := fun i =>
  ⟨Real.arctan (fieldCoordinates ω i),(Real.neg_pi_div_two_lt_arctan _).le,
    (Real.arctan_lt_pi_div_two _).le⟩

theorem chart_continuous : Continuous chart :=
  continuous_pi fun i => (Real.continuous_arctan.comp
    (continuous_pi_iff.mp (continuous_fieldCoordinates (N := 2)) i)).subtype_mk _

theorem chart_injective : Function.Injective chart :=
  fun _ _ h => fieldCoordinates_injective (funext fun i =>
    Real.arctan_injective (congrArg (fun a : Set.Icc (-(π/2) : ℝ) (π/2) => a.val) (congrFun h i)))

theorem chart_factor (F : Field 2 →ᵇ ℝ) :
    ∃ f : Atlas → ℝ, Measurable f ∧ F = f ∘ chart := by
  have hm : Measurable[MeasurableSpace.comap chart inferInstance] (fun ω => F ω) := by
    let : MeasurableSpace (Field 2) := MeasurableSpace.comap chart inferInstance
    refine measurable_of_isClosed fun s hs => ?_
    have hσ := (field_sigmaCompactSpace 2).isSigmaCompact_univ.of_isClosed_subset
      (hs.preimage F.continuous) (Set.subset_univ _)
    refine ⟨chart '' (F ⁻¹' s),?_,chart_injective.preimage_image _⟩
    obtain ⟨K,hK,hcov⟩ := hσ.image chart_continuous
    rw [← hcov]
    exact MeasurableSet.iUnion fun k => (hK k).measurableSet
  exact hm.exists_eq_measurable_comp

theorem chart_density (Q : FieldLaw 2) (F : Field 2 →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Atlas →ᵇ ℝ, (∫ ω, |F ω - G (chart ω)| ∂Q.toMeasure) < ε := by
  obtain ⟨f,hf,he⟩ := chart_factor F
  have ht := chart_continuous.measurable.aemeasurable (μ := Q.toMeasure)
  have hi : Integrable f (Q.toMeasure.map chart) := by
    rw [integrable_map_measure hf.aestronglyMeasurable ht,← he]
    exact F.integrable _
  obtain ⟨G,hG,_⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  rw [integral_map ht (hf.fun_sub G.continuous.measurable).norm.aestronglyMeasurable] at hG
  refine ⟨G,?_⟩
  rw [he]
  simpa only [Function.comp_apply,Real.norm_eq_abs] using hG.trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
