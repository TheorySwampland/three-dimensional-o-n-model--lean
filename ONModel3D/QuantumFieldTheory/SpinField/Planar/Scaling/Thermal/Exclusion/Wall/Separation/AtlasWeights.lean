module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.AtlasLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Allocation

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! Simultaneous Radon–Nikodym weights of every outcome of a
magnetic report. Their sum is controlled pointwise, including
on the record outside the support of its law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {α : Type} [Fintype α] {Z : α → ι → Reading} {M : α → FiniteMeasure Atlas}

theorem atlas_weights (hm : ∑ a, (M a).toMeasure = (chartLaw Q).toMeasure) :
    ∃ y : α → Atlas → ℝ, Allocation y ∧ ∀ a, ∀ G : Atlas →ᵇ ℝ,
      (∫ x, G x ∂(M a).toMeasure) =
        ∫ ω, y a (chart ω) * G (chart ω) ∂Q.toMeasure := by
  let μ := (chartLaw Q).toMeasure
  have hμ (a) : (M a).toMeasure ≪ μ := by
    apply Measure.absolutelyContinuous_of_le
    exact (Finset.single_le_sum (f := fun a => (M a).toMeasure)
      (fun _ _ => bot_le) (Finset.mem_univ a)).trans_eq hm
  let f := fun a x => ((M a).toMeasure.rnDeriv μ x).toReal
  have hf (a) : Measurable (f a) :=
    ((M a).toMeasure.measurable_rnDeriv μ).ennreal_toReal
  have hn (a x) : 0 ≤ f a x := ENNReal.toReal_nonneg
  have hi (a) (_ : a ∈ Finset.univ) : Integrable (f a) μ :=
    Measure.integrable_toReal_rnDeriv
  let E := {x | ∑ a, f a x ≤ 1}
  have he : MeasurableSet E :=
    measurableSet_le (Finset.measurable_fun_sum _ fun a _ => hf a) measurable_const
  have ht : ∀ᵐ x ∂μ, x ∈ E := by
    refine ae_le_of_forall_setIntegral_le (integrable_finsetSum _ hi)
      (integrable_const (1:ℝ)) fun s hs _ => ?_
    have h₁ (a) : (∫ x in s, f a x ∂μ) = ∫ x in s, (1:ℝ) ∂(M a).toMeasure := by
      rw [setIntegral_const,smul_eq_mul,mul_one]
      exact Measure.setIntegral_toReal_rnDeriv (hμ a) _
    rw [integral_finsetSum _ fun a ha => (hi a ha).integrableOn]
    simp_rw [h₁, ← integral_indicator hs]
    rw [← integral_finsetSum_measure fun _ _ => (integrable_const _).indicator hs,hm]
  let y := fun a => E.indicator (f a)
  have hy (a) : Measurable (y a) := (hf a).indicator he
  refine ⟨y,⟨hy,fun a x => ?_,fun x => ?_⟩,fun a G => ?_⟩
  · by_cases h : x ∈ E
    · have hh := (Finset.single_le_sum (f := fun a => f a x) (fun _ _ => hn _ _)
        (Finset.mem_univ a)).trans (show ∑ a, f a x ≤ 1 from h)
      simpa only [y,Set.indicator_of_mem h] using
        (show f a x ∈ Set.Icc (0:ℝ) 1 from ⟨hn a x,hh⟩)
    simp [y,h]
  · by_cases h : x ∈ E
    · simpa only [y,Set.indicator_of_mem h] using (show ∑ a, f a x ≤ 1 from h)
    simp [y,h]
  have hg : Measurable (fun x => y a x * G x) := (hy a).mul G.continuous.measurable
  have ha := setIntegral_toReal_rnDeriv_mul' (hμ a) G Set.univ
  rw [setIntegral_univ,setIntegral_univ] at ha
  rw [← integral_map chart_continuous.measurable.aemeasurable hg.aestronglyMeasurable,
    ← ha]
  exact integral_congr_ae (ht.mono fun x hx => congrArg (· * G x)
    (Set.indicator_of_mem hx (f a)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
