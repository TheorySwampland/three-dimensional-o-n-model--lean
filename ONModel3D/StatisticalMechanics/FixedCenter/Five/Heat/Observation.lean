module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.PathIntegral
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Dual
import Mathlib.Tactic.Linarith

/-! The integrated loss of velocity under Gaussian observation is at most twice
the cost decrease between the original plan and the smoothed optimum.
This is the second comparison in `centerstep/heat.md` (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem loss_le_cost_drop {K : Set E} (hK : IsCompact K) (hk : Convex ℝ K)
    (hc : RegularCost c L) (hp : IsPlan μ ν π) (hi : Integrable id μ) (hj : Integrable id ν)
    (hπ : ∀ᵐ u ∂π, displacement u ∈ K) (hσ : 0 < σ)
    (hρ : IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) / 2 ≤
      (∫ u, cost c u ∂π) - ∫ u, cost c u ∂ρ := by
  have := hp.probability
  have := probability_observed μ measurable_id σ
  have := probability_observed ν measurable_id σ
  have h1 := integrable_observed measurable_id hi σ
  have h2 := integrable_observed measurable_id hj σ
  obtain ⟨φ, ψ, h⟩ := exists_dual_univ h1 h2 hc.lipschitz_cost hρ
  have hπi : Integrable id π := (hp.integrable_fst hi).prodMk (hp.integrable_snd hj)
  rw [h.integral_eq hρ.toIsPlan (integrable_lipschitz h1 h.left)
    (integrable_lipschitz h2 h.right)]
  exact loss_le_dual_drop hK hk hc h.left.choose_spec h.right.choose_spec
    (fun x y => h.le x (mem_univ _) y (mem_univ _)) hp hπi hπ hσ

omit [Fintype ι] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem displacement_mem_box {d : E} (hp : IsPlan μ ν π)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 d) (hν : ∀ᵐ y ∂ν, y ∈ Icc 0 d) :
    ∀ᵐ u ∂π, displacement u ∈ Icc (-d) d := by
  filter_upwards [hp.ae_prod hμ hν] with u hu
  exact ⟨fun i => by
    change -d i ≤ u.1 i - u.2 i
    have hx : 0 ≤ u.1 i := hu.1.1 i
    have hy := hu.2.2 i
    linarith, fun i => by
    change u.1 i - u.2 i ≤ d i
    have hx := hu.1.2 i
    have hy : 0 ≤ u.2 i := hu.2.1 i
    linarith⟩

theorem first_moment_compact {K : Set E} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) :
    Integrable id μ := by
  have h : IntegrableOn id K μ := continuousOn_id.integrableOn_compact hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

theorem loss_le_cost_drop_box {d : E} (hc : RegularCost c L) (hp : IsPlan μ ν π)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 d) (hν : ∀ᵐ y ∂ν, y ∈ Icc 0 d) (hσ : 0 < σ)
    (hρ : IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) / 2 ≤
      (∫ u, cost c u ∂π) - ∫ u, cost c u ∂ρ :=
  loss_le_cost_drop isCompact_Icc (convex_Icc _ _) hc hp
    (first_moment_compact isCompact_Icc hμ) (first_moment_compact isCompact_Icc hν)
    (displacement_mem_box hp hμ hν) hσ hρ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
