module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Box
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Extension

/-! Ordered optimal transport for the unbounded observations in `centerstep/heat.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Transport

variable {ι : Type} [Fintype ι] {p q : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ → ℝ}

/-- A convex Lipschitz displacement cost on all of space has an ordered optimizer
for two positive continuous densities satisfying the lattice condition. -/
theorem exists_ordered_univ (hp : HasDensity univ p μ) (hq : HasDensity univ q ν)
    (h : Cross univ p q) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hc : ConvexOn ℝ univ c) (hL : ∃ L, LipschitzWith L c) :
    ∃ π, IsOptimal μ ν (cost c) π ∧ ∀ᵐ z ∂π, z.2 ≤ z.1 :=
  exists_ordered_univ_of_box hp hq h hμ hν hc hL (fun hx hy => exists_ordered hx hy)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
