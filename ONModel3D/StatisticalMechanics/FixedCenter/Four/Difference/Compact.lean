module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Window

/-! Integrability on the support of the cutoffs. These estimates need
only compactness of one finite graph, with no bound on the tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open Four.Stream MeasureTheory
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν] {K R s : ℝ} (G : Graph N V E)

theorem integrable_profile (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1) (hx : ∀ᵐ ω ∂ν, ∀ j, |ω.2 j| ≤ R)
    {F : Profile N V E → ℝ} (hf : Continuous F) :
    Integrable (fun ω => F (View.record G s ω)) ν := by
  let D : Set (Snapshot N V E) :=
    (Set.univ ×ˢ Metric.closedBall 0 K) ×ˢ Metric.closedBall 0 R
  have hc : IsCompact D := (isCompact_univ.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)
  have hm : ∀ᵐ ω ∂ν, ω ∈ D := by
    filter_upwards [hq,hx] with ω hq' hx'
    refine ⟨⟨Set.mem_univ _,?_⟩,?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hK).mpr hq'
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hR).mpr hx'
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact ContinuousOn.integrableOn_compact hc (hf.comp (View.continuous_record G s)).continuousOn

variable [DecidableEq V] [DecidableEq E]

theorem integrable_signal_mul (hK : 0 ≤ K) (hR : 0 ≤ R) (hs : 0 < s)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1) (hx : ∀ᵐ ω ∂ν, ∀ j, |ω.2 j| ≤ R)
    (hT : ∀ᵐ ω ∂ν, ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (k : Bool) (i : Side E) {F : Profile N V E → ℝ} (hf : Continuous F) :
    Integrable (fun ω => signal G s k ω i * F (View.record G s ω)) ν := by
  refine (integrable_profile G hK hR hq hx hf).bdd_mul
    (measurable_signal G s k i).aestronglyMeasurable (c := 4*(K+s⁻¹)) ?_
  filter_upwards [hq,hT] with ω hq' hT' using signal_bound G hs hK hq' hT' k i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
