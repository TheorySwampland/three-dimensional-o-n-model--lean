module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Square

/-! The shifted quadratic observable is an unbiased estimator for the
sum of the squared original readings. Its variance therefore bounds the
variance of the latter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

omit [Fintype T] [DecidableEq T] in
theorem variance_channel (S : Finset T) (Y : T → ℝ) (a : ℝ) :
    (signal S Y - a)^2 ≤
      ∫ x, (observable x - (a + S.card))^2 ∂channel S Y := by
  have hi : MemLp observable 2 (channel S Y) := memLp_gaussian _ _
  have hh := hi.sub (memLp_const (a + S.card))
  have hv := variance_nonneg _ _ |>.trans_eq (variance_eq_sub hh)
  simp only [Pi.sub_apply, Pi.pow_apply] at hv
  rw [integral_sub (hi.integrable (by norm_num)) (integrable_const _), channel_obs,
    integral_const, probReal_univ, one_smul, add_sub_add_right_eq_sub] at hv
  exact sub_nonneg.mp hv

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] {Y : Ω → T → ℝ}

omit [DecidableEq T] in
theorem variance_le (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν] (hY : Continuous Y) :
    (∫ ω, (signal S (Y ω) - ∫ t, signal S (Y t) ∂ν)^2 ∂ν) ≤
      ∫ x, (observable x - ∫ y, observable y ∂law S ν Y)^2 ∂law S ν Y := by
  have := probability S ν hY
  let a := ∫ t, signal S (Y t) ∂ν
  let f := fun x : S → ℝ => (observable x - (a + S.card))^2
  have hi : Integrable f (law S ν Y) :=
    ((memLp_obs S ν hY).sub (memLp_const (a + S.card))).integrable_sq
  have hm : Measurable f :=
    ((continuous_obs.sub continuous_const).pow 2).measurable
  rw [integral_obs_law S ν hY, integral_law S ν hY.measurable hm hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_inner S ν hY.measurable hm hi)
    (ae_of_all _ fun ω => variance_channel S (Y ω) a)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
