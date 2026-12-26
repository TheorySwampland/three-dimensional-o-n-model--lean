module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Observation
import Mathlib.Tactic.Linarith

/-! The optimal value along Gaussian convolution and its lower support from a
fixed pair of dual potentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport
open scoped NNReal

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))}
    {φ ψ : (ι → ℝ) → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- Minimum cost at noise scale `σ` whenever an optimal plan exists. -/
def heatCost (μ ν : Measure E) (c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ρ, IsPlan (observed μ id σ) (observed ν id σ) ρ ∧
    r = ∫ u, cost c u ∂ρ}

/-- Value of a given dual pair along the two Gaussian convolutions. -/
def dualValue (μ ν : Measure E) (φ ψ : E → ℝ) (σ : ℝ) : ℝ :=
  (∫ z, φ z ∂observed μ id σ) + ∫ w, ψ w ∂observed ν id σ

theorem observed_zero (μ : Measure E) : observed μ id 0 = μ := by
  have he : read (id : E → E) 0 = Prod.fst := by ext u i; simp [read]
  rw [observed, he, Measure.map_fst_prod, measure_univ, one_smul]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem heatCost_eq (hp : IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ) :
    heatCost μ ν c σ = ∫ u, cost c u ∂ρ := by
  refine IsLeast.csInf_eq ⟨⟨ρ, hp.toIsPlan, rfl⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact hp.minimal _ hτ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem heatCost_zero (hp : IsOptimal μ ν (cost c) π) :
    heatCost μ ν c 0 = ∫ u, cost c u ∂π :=
  heatCost_eq (by simpa only [observed_zero] using hp)

theorem heatCost_eq_dual (hp : IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ)
    (h : Dual univ (cost c) ρ φ ψ) (hi : Integrable id μ) (hj : Integrable id ν) :
    heatCost μ ν c σ = dualValue μ ν φ ψ σ := by
  have := probability_observed μ measurable_id σ
  have := probability_observed ν measurable_id σ
  rw [heatCost_eq hp, dualValue]
  exact h.integral_eq hp.toIsPlan
    (integrable_lipschitz (integrable_observed measurable_id hi σ) h.left)
    (integrable_lipschitz (integrable_observed measurable_id hj σ) h.right)

theorem dualValue_le_heatCost (hc : ∃ H, LipschitzWith H (cost (ι := ι) c))
    (h : Dual univ (cost c) ρ φ ψ) (hi : Integrable id μ) (hj : Integrable id ν)
    (σ : ℝ) : dualValue μ ν φ ψ σ ≤ heatCost μ ν c σ := by
  have := probability_observed μ measurable_id σ
  have := probability_observed ν measurable_id σ
  have hi' := integrable_observed measurable_id hi σ
  have hj' := integrable_observed measurable_id hj σ
  have hφ := integrable_lipschitz hi' h.left
  have hψ := integrable_lipschitz hj' h.right
  refine le_csInf ⟨_, _, IsPlan.prod, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  rw [dualValue, ← hτ.integral_fst hφ.aestronglyMeasurable,
    ← hτ.integral_snd hψ.aestronglyMeasurable,
    ← integral_add (hτ.integrable_fst hφ) (hτ.integrable_snd hψ)]
  exact integral_mono ((hτ.integrable_fst hφ).add (hτ.integrable_snd hψ))
    (hτ.integrable_lipschitz hi' hj' hc) fun u => h.le _ (mem_univ _) _ (mem_univ _)

theorem heatCost_le_plan {d : E} (hc : RegularCost c L) (hp : IsPlan μ ν π)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 d) (hν : ∀ᵐ y ∂ν, y ∈ Icc 0 d) (hσ : 0 < σ)
    (hρ : IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ) :
    heatCost μ ν c σ ≤ ∫ u, cost c u ∂π := by
  have he := loss_le_cost_drop_box hc hp hμ hν hσ hρ
  have hn : 0 ≤ ∫ s in (0 : ℝ)..1, loss π c σ s :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      integral_nonneg fun _ => error_nonneg _ _ _ _ _ _
  rw [heatCost_eq hρ]
  linarith only [he, hn]

omit [IsProbabilityMeasure ν] in
/-- A single Lipschitz constant works for all optimal supporting duals. -/
theorem exists_controlled_dual {H : ℝ≥0} (hc : LipschitzWith H (cost (ι := ι) c))
    (hi : Integrable id μ) (hj : Integrable id ν) (hp : IsOptimal μ ν (cost c) π) :
    ∃ φ ψ, Dual univ (cost c) π φ ψ ∧ LipschitzWith H φ ∧ LipschitzWith H ψ := by
  have := hp.toIsPlan.probability
  have hs : ∀ᵐ u ∂π, u ∈ π.support := Measure.support_mem_ae
  have h := hp.cyclic hc.continuous (hp.toIsPlan.integrable_lipschitz hi hj ⟨_, hc⟩)
  obtain ⟨φ, ψ, hφ, hψ, hle, he⟩ := h.exists_potential hs.exists hc
  exact ⟨φ, ψ, ⟨⟨_, hφ⟩, ⟨_, hψ⟩, fun x _ y _ => hle x y, hs.mono he⟩, hφ, hψ⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
