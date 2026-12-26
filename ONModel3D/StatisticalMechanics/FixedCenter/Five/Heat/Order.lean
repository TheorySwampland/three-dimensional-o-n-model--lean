module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Flow
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.ApproximationBox
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Extension

/-! The order hypothesis on boxes gives ordered optimal smoothed plans and ordered
posterior couplings, by the two Gaussian lattice inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {d : ι → ℝ} {σ L k J : ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))} {p q a b : (ι → ℝ) → ℝ}
    {Sp Sq : (ι → ℝ) → ι → ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem orderedFlow_of_smooth (hs : SmoothOrder ι)
    (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hc : RegularCost c L) : OrderedFlow μ ν c := by
  constructor
  · intro σ hσ
    have := probability_observed μ measurable_id σ
    have := probability_observed ν measurable_id σ
    have hi := first_moment_compact isCompact_Icc (hp.ae_mem measurableSet_Icc)
    have hj := first_moment_compact isCompact_Icc (hq.ae_mem measurableSet_Icc)
    exact exists_ordered_univ_of_box (hasDensity_observed μ measurable_id hσ)
      (hasDensity_observed ν measurable_id hσ) (cross_density hd hp hq h σ)
      (integrable_observed measurable_id hi σ) (integrable_observed measurable_id hj σ)
      hc.convex ⟨_, hc.lipschitz⟩
      (fun hp' hq' h' hc' => exists_ordered_of_smooth hs hp' hq' h' hc')
  · intro σ hσ z w hwz
    have := probability_post μ measurable_id hσ z
    have := probability_post ν measurable_id hσ w
    obtain ⟨η, hη, ho⟩ := exists_ordered_of_smooth hs (hasDensity_post hp hσ z)
      (hasDensity_post hq hσ w) (cross_post hp hq h hσ hwz) hc.convex
    exact ⟨η, hη.toIsPlan, ho⟩

variable [DecidableEq ι]

theorem loss_le_of_smooth (hs : SmoothOrder ι)
    (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsOptimal μ ν (cost c) π) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) ≤
      σ ^ 2 * (2 * k * (∫ u, cost c u ∂π) + J) :=
  loss_of_orderedFlow hd hp hq hSp hSq hc hB hJ hπ
    (orderedFlow_of_smooth hs hd hp hq h hc) hσ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
