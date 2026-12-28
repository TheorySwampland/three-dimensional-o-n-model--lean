module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Atlas

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Bounded measurable functions of the entire field can be
approximated in the field law. The proof uses only countably many
Hermite coordinates and does not metrize the distribution space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Critical MeasureTheory OrderedPhase
open scoped BoundedContinuousFunction

theorem field_factor {f : Field 2 → ℝ} (hf : Measurable f) :
    ∃ g : Atlas → ℝ, Measurable g ∧ f = g ∘ chart := by
  have he : (inferInstance : MeasurableSpace (Field 2)) ≤
      MeasurableSpace.comap chart inferInstance := by
    rw [BorelSpace.measurable_eq (α := Field 2),borel_eq_generateFrom_isClosed]
    refine MeasurableSpace.generateFrom_le fun s hs => ?_
    have ht : IsClosed s := hs
    have hσ := (field_sigmaCompactSpace 2).isSigmaCompact_univ.of_isClosed_subset ht
      (Set.subset_univ s)
    refine ⟨chart '' s,?_,chart_injective.preimage_image _⟩
    obtain ⟨K,hK,hcov⟩ := hσ.image chart_continuous
    rw [← hcov]
    exact MeasurableSet.iUnion fun k => (hK k).measurableSet
  exact (hf.mono he le_rfl).exists_eq_measurable_comp

private theorem truncate_error {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (y : ℝ) :
    |x - max 0 (min 1 y)| ≤ |x - y| := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    rcases le_total 0 y with hy | hy
    · rw [max_eq_right hy]
    rw [max_eq_left hy,sub_zero,abs_of_nonneg hx.1]
    exact (show x ≤ x-y by linarith only [hy]).trans (le_abs_self _)
  rw [min_eq_left h,max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr hx.2),
    abs_of_nonpos (sub_nonpos.mpr (hx.2.trans h))]
  linarith only [h]

theorem field_density (Q : FieldLaw 2) {f : Field 2 → ℝ}
    (hf : Measurable f) (hb : ∀ ω, f ω ∈ Set.Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Field 2 →ᵇ ℝ, (∀ ω, G ω ∈ Set.Icc (0:ℝ) 1) ∧
      (∫ ω, |f ω - G ω| ∂Q.toMeasure) < ε := by
  have hi : Integrable f Q.toMeasure :=
    .of_bound hf.aestronglyMeasurable 1 (.of_forall fun ω =>
      (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  obtain ⟨g,hg,he⟩ := field_factor hf
  have ht := chart_continuous.measurable.aemeasurable (μ := Q.toMeasure)
  have hh : Integrable g (Q.toMeasure.map chart) :=
    (integrable_map_measure hg.aestronglyMeasurable ht).mpr (he ▸ hi)
  obtain ⟨H,hH,_⟩ := hh.exists_boundedContinuous_integral_sub_le (half_pos hε)
  rw [integral_map ht (hg.fun_sub H.continuous.measurable).norm.aestronglyMeasurable] at hH
  let T := H.compContinuous ⟨_,chart_continuous⟩
  have ha (ω) : max 0 (min 1 (T ω)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  let G : Field 2 →ᵇ ℝ := .ofNormedAddCommGroup (fun ω => max 0 (min 1 (T ω)))
    (continuous_const.max (continuous_const.min T.continuous)) 1
    (fun ω => (Real.norm_of_nonneg (ha ω).1).trans_le (ha ω).2)
  refine ⟨G,ha,(integral_mono (hi.sub (G.integrable _)).abs (hi.sub (T.integrable _)).abs
    (fun ω => truncate_error (hb ω) (T ω))).trans_lt ?_⟩
  rw [he]
  change (∫ ω, |g (chart ω) - H (chart ω)| ∂Q.toMeasure) < ε
  simpa only [Real.norm_eq_abs] using
    hH.trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
