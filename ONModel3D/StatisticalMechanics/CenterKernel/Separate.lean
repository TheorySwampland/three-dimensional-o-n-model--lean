module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! The probability of a gap at the initial layer of a coupled strip,
center-kernel/rigid.md, lines 43–51 and 85–90. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

theorem probability_gap {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    {g : X → ℝ} (hm : Measurable g) (hb : ∀ x, |g x| ≤ 2) {δ : ℝ} (hδ : 0 < δ)
    (h : 2 * δ^2 ≤ ∫ x, g x ∂μ.toMeasure) :
    δ^2 / 2 ≤ μ.toMeasure.real {x | δ^2 ≤ g x} := by
  let S := {x | δ^2 ≤ g x}
  have hs : MeasurableSet S := measurableSet_le measurable_const hm
  have hi : Integrable g μ.toMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable 2
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  have hj := (integrable_const (μ := μ.toMeasure) (2 : ℝ)).indicator hs
  have hu : (∫ x, g x ∂μ.toMeasure) ≤
      ∫ x, δ^2 + S.indicator (fun _ => (2 : ℝ)) x ∂μ.toMeasure := by
    refine integral_mono hi ((integrable_const _).add hj) fun x => ?_
    change g x ≤ δ^2 + S.indicator (fun _ => (2 : ℝ)) x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_of_le (pow_pos hδ _).le (le_of_abs_le (hb x))
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact le_of_not_ge hx
  rw [integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hs, smul_eq_mul] at hu
  change δ^2 / 2 ≤ μ.toMeasure.real S
  linarith only [h, hu]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
