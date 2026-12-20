module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-! Keep a positive-probability event on which the initial separation
persists and the total error is bounded, center-kernel/rigid.md,
lines 85–90, and center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

theorem probability_joint {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    {A B : Set X} {δ : ℝ} (hd : 0 < δ) (ha : δ^2/2 ≤ μ.toMeasure.real A)
    (hb : μ.toMeasure.real B ≤ δ^2/4) {f : X → ℝ} (hi : Integrable f μ.toMeasure)
    (hp : ∀ x, 0 ≤ f x) (hs : (∫ x, f x ∂μ.toMeasure) ≤ 2) :
    δ^2/8 ≤ μ.toMeasure.real {x | x ∈ A ∧ x ∉ B ∧ f x ≤ 16/δ^2} := by
  let G := {x | x ∈ A ∧ x ∉ B ∧ f x ≤ 16/δ^2}
  let H := {x | 16/δ^2 ≤ f x}
  have hm : 16/δ^2 * μ.toMeasure.real H ≤ 2 :=
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp) hi _).trans hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hd)] at hm
  have hc : A ⊆ G ∪ (B ∪ H) := by
    intro x hx
    by_cases hB : x ∈ B
    · exact .inr (.inl hB)
    rcases le_total (f x) (16/δ^2) with h | h
    · exact .inl ⟨hx, hB, h⟩
    · exact .inr (.inr h)
  have hu := (ha.trans (measureReal_mono hc)).trans (measureReal_union_le _ _)
  change δ^2/8 ≤ μ.toMeasure.real G
  linarith only [hu, hb, hm, measureReal_union_le (μ := μ.toMeasure) B H]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
