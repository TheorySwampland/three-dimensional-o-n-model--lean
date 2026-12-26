module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Boundary
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Slope
import Mathlib.Tactic.Linarith

/-! The boundary correction in the score inequality `centerstep/heat.md` (4)
is nonpositive for an ordered posterior coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Filter Transport

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {p q : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Sp Sq : (ι → ℝ) → ι → ℝ} {σ : ℝ}
local notation "E" => (ι → ℝ)

/-- Ordered distributions with continuous positive densities compare the expected
logarithmic slopes, including both boundary contributions. -/
theorem slope_of_order (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (ρ : Measure (E × E)) (hρ : IsPlan μ ν ρ) (hord : ∀ᵐ u ∂ρ, u.2 ≤ u.1) (i : ι) :
    (∫ y, Sq y i ∂ν) ≤ ∫ x, Sp x i ∂μ := by
  refine le_of_tendsto_of_tendsto (tendsto_boundaryFlux hd hq hSq i)
    (tendsto_boundaryFlux hd hp hSp i) (.of_forall fun n => ?_)
  let f (x : E) := boundaryFlux (d i) n (x i)
  have hf : Continuous f := (continuous_boundaryFlux _ n).comp (continuous_apply i)
  have hi := integrable_on_box hp hf.continuousOn
  have hj := integrable_on_box hq hf.continuousOn
  apply neg_le_neg
  rw [← hρ.integral_fst hi.aestronglyMeasurable, ← hρ.integral_snd hj.aestronglyMeasurable]
  refine integral_mono_ae (hρ.integrable_fst hi) (hρ.integrable_snd hj) ?_
  filter_upwards [hord] with u hu
  exact antitone_boundaryFlux _ _ (hu i)

private theorem integral_postSlope (hp : HasDensity (Icc 0 d) p μ) (hSp : LogSlope d p Sp)
    (hσ : 0 < σ) (z : E) (i : ι) :
    (∫ x, postSlope Sp σ z x i ∂post μ id σ z) =
      (∫ x, Sp x i ∂post μ id σ z) - score μ σ z i := by
  have := probability_post μ measurable_id hσ z
  have h := hasDensity_post hp hσ z
  exact integral_sub (integrable_on_box h ((continuous_apply i).comp_continuousOn hSp.cont))
    (integrable_on_box h (((continuous_apply i).sub continuous_const).div_const _).continuousOn)

/-- Under a posterior order, the noise scores differ by at most the expected
difference of the original logarithmic slopes. -/
theorem score_le (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hσ : 0 < σ) (z w : E) (ρ : Measure (E × E))
    (hρ : IsPlan (post μ id σ z) (post ν id σ w) ρ) (hord : ∀ᵐ u ∂ρ, u.2 ≤ u.1) (i : ι) :
    score μ σ z i - score ν σ w i ≤
      (∫ x, Sp x i ∂post μ id σ z) - ∫ y, Sq y i ∂post ν id σ w := by
  have := probability_post μ measurable_id hσ z
  have := probability_post ν measurable_id hσ w
  have h := slope_of_order hd (hasDensity_post hp hσ z) (hasDensity_post hq hσ w)
    (logSlope_post hSp μ σ z) (logSlope_post hSq ν σ w) ρ hρ hord i
  rw [integral_postSlope hq hSq hσ, integral_postSlope hp hSp hσ] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
