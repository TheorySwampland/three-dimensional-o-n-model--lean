module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.ApproximationPlan
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Limit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.SpecificLimits.Basic

/-! The compact-box order theorem for smooth costs implies existence of an ordered
optimal plan for every convex cost, including the one-sided linear and quadratic costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Filter MeasureTheory Set
open scoped Topology

/-- The smooth case of the order theorem. -/
def SmoothOrder (ι : Type*) [Fintype ι] : Prop :=
  ∀ {a b : ι → ℝ} {p q : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ → ℝ} {H : ℝ} {π : Measure ((ι → ℝ) × (ι → ℝ))},
    IsOptimal μ ν (cost c) π → HasDensity (Icc a b) p μ → HasDensity (Icc a b) q ν →
      Cross (Icc a b) p q → Smooth c → (∀ x, deriv (deriv c) x ≤ 1) →
        (∀ x, |deriv c x| ≤ H) → ∀ᵐ z ∂π, z.2 ≤ z.1

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {p q : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {c : ℝ → ℝ}

/-- Pass to a weak limit of ordered approximate minimizers on the same box. -/
theorem exists_ordered_of_smooth (hs : SmoothOrder ι)
    (hp : HasDensity (Icc a b) p μ) (hq : HasDensity (Icc a b) q ν)
    (h : Cross (Icc a b) p q) (hc : ConvexOn ℝ univ c) :
    ∃ π, IsOptimal μ ν (cost c) π ∧ ∀ᵐ z ∂π, z.2 ≤ z.1 := by
  have hμ := hp.ae_mem measurableSet_Icc
  have hν := hq.ae_mem measurableSet_Icc
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) := Approximation.exists_approximate hc isCompact_Icc hμ hν
    (show 0 < ε n by unfold ε; positivity)
    (fun hπ hf hb hsl => hs hπ hp hq h hf hb hsl)
  choose π hp' ho hl using he
  obtain ⟨ρ, hρ, φ, hφ, ht⟩ := (isCompact_plans isCompact_Icc hμ hν).tendsto_subseq
    (x := π) (fun n => hp' n)
  refine ⟨ρ.toMeasure, ⟨hρ, fun τ hτ => ?_⟩, Heat.ordered_limit ht (fun n => ho (φ n))⟩
  have hc' : Continuous (cost (ι := ι) c) := continuous_cost (Approximation.continuous_of_convex hc)
  have hconv := continuousOn_integral_plans isCompact_Icc hμ hν hc'.continuousOn ρ hρ
  have hv := hconv.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall (fun n => hp' (φ n))⟩)
  have hu : Tendsto (fun n => (∫ z, cost c z ∂τ) + 2 * Fintype.card ι * ε (φ n))
      atTop (𝓝 (∫ z, cost c z ∂τ)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      (((hε.comp hφ.tendsto_atTop).const_mul (2 * (Fintype.card ι : ℝ))).const_add
        (∫ z, cost c z ∂τ))
  exact le_of_tendsto_of_tendsto hv hu (.of_forall fun n => hl (φ n) τ hτ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
end
