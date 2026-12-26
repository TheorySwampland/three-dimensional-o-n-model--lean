module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Test
import Mathlib.Tactic

/-! Lifting a weighted excess to a larger Gaussian record. The test on the old
record can be selected by the sign of the old signed density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {F G : Ω → ℝ} {B C D L p h t : ℝ}

variable [Fintype T] [SFinite ν] {f : (S → ℝ) → ℝ}

theorem Test.integrable_positive (hf : Test S Y C f) (hY : Measurable Y) (hF : Integrable F ν) :
    Integrable (fun x => f x * max (mix S ν Y F x) 0) := by
  have he (x) : f x * max (mix S ν Y F x) 0 = max (f x * mix S ν Y F x) 0 := by
    rw [mul_max_of_nonneg _ _ (hf.nonneg x), mul_zero]
  simp only [he]
  exact (hf.integrable_mix hY hF).sup (integrable_zero _ _ _)

theorem Test.positive_le (hf : Test S Y C f) (hY : Measurable Y) (hF : Integrable F ν)
    (hs : S ⊆ R) :
    (∫ x, f x * max (mix S ν Y F x) 0) ≤
      ∫ x, f (Noise.project hs x) * max (mix R ν Y F x) 0 := by
  let g (x : S → ℝ) := if 0 ≤ mix S ν Y F x then f x else 0
  have hg : Test S Y C g := by
    apply hf.of_le (Measurable.ite (measurableSet_le measurable_const
      (continuous_mix S hY hF).measurable) hf.measurable measurable_const)
    · intro x
      split <;> first | exact hf.nonneg _ | exact le_rfl
    intro x
    split <;> first | exact hf.nonneg _ | exact le_rfl
  have he (x) : f x * max (mix S ν Y F x) 0 = g x * mix S ν Y F x := by
    unfold g
    split
    · rw [max_eq_left ‹_›]
    · rw [max_eq_right (le_of_not_ge ‹_›), mul_zero, zero_mul]
  simp only [he]
  have ht := hg.project hs
  have hh : (∫ x, g x * mix S ν Y F x) =
      ∫ x, g (Noise.project hs x) * mix R ν Y F x := by
    rw [hg.integral_mix hY hF, ht.integral_mix hY hF]
    simp only [integral_project hs _ g hg.measurable]
  rw [hh]
  refine integral_mono (ht.integrable_mix hY hF)
    ((hf.project hs).integrable_positive hY hF) (fun x => ?_)
  dsimp only [g]
  split
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hf.nonneg _)
  rw [zero_mul]
  exact mul_nonneg (hf.nonneg _) (le_max_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
