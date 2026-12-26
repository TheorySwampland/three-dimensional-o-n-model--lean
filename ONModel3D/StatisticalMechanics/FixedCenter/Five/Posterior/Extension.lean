module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Restriction
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Tight
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Cost

/-! Extension of the ordered optimum from boxes to the whole space in
`centerstep/heat.md`. Transfer cyclic monotonicity on the supports, then invoke
global Lipschitz duality. This only asks for first moments of the limiting laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Filter Transport
open scoped Topology

section Limit

variable {A : Type*} [NormedAddCommGroup A] [ProperSpace A] [MeasurableSpace A] [BorelSpace A]
  [Preorder A] [OrderClosedTopology A] {μ ν : ℕ → ProbabilityMeasure A} {p q : ProbabilityMeasure A}
  {C : A × A → ℝ} {π : ℕ → ProbabilityMeasure (A × A)}

/-- A limit of ordered optimal plans with convergent marginals gives an ordered
optimal plan, assuming integrability of the costs before the limit and first
moments afterwards. -/
theorem ordered_optimal_limit (hm : Tendsto μ atTop (𝓝 p)) (hn : Tendsto ν atTop (𝓝 q))
    (hp : Integrable id p.toMeasure) (hq : Integrable id q.toMeasure)
    (hC : ∃ L, LipschitzWith L C)
    (hπ : ∀ n, IsOptimal (μ n).toMeasure (ν n).toMeasure C (π n).toMeasure)
    (hi : ∀ n, Integrable C (π n).toMeasure)
    (ho : ∀ n, ∀ᵐ z ∂(π n).toMeasure, z.2 ≤ z.1) :
    ∃ ρ, IsOptimal p.toMeasure q.toMeasure C ρ ∧ ∀ᵐ z ∂ρ, z.2 ≤ z.1 := by
  obtain ⟨ρ, hρ, φ, _, ht⟩ := exists_plan_limit hm hn (fun n => (hπ n).toIsPlan)
  have hc := cyclic_limit hC.choose_spec.continuous ht fun n =>
    (hπ (φ n)).cyclic hC.choose_spec.continuous (hi (φ n))
  obtain ⟨f, g, h⟩ := exists_dual_of_cyclic hC hc
  refine ⟨ρ.toMeasure, h.isOptimal hρ (.of_forall mem_univ) (.of_forall mem_univ)
    (integrable_lipschitz hp h.left) (integrable_lipschitz hq h.right)
    (fun _ hr => hr.integrable_lipschitz hp hq hC), ?_⟩
  exact ordered_limit ht fun n => ho (φ n)

end Limit

variable {ι : Type} [Fintype ι] {p q : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)

/-- Given the compact-box theorem, positive continuous densities on all of space
admit an ordered optimal plan for every Lipschitz convex displacement cost. -/
theorem exists_ordered_univ_of_box (hp : HasDensity univ p μ) (hq : HasDensity univ q ν)
    (h : Cross univ p q) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hc : ConvexOn ℝ univ c) (hL : ∃ L, LipschitzWith L c)
    (hbox : ∀ {a b : E} {p' q' : E → ℝ} {μ' ν' : Measure E}
      [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'],
      HasDensity (Icc a b) p' μ' → HasDensity (Icc a b) q' ν' →
      Cross (Icc a b) p' q' → ConvexOn ℝ univ c →
      ∃ π, IsOptimal μ' ν' (cost c) π ∧ ∀ᵐ z ∂π, z.2 ≤ z.1) :
    ∃ π, IsOptimal μ ν (cost c) π ∧ ∀ᵐ z ∂π, z.2 ≤ z.1 := by
  have hC := lipschitz_cost ι hL
  have he (n : ℕ) : ∃ π : ProbabilityMeasure (E × E),
      IsOptimal (truncateLaw hp n).toMeasure (truncateLaw hq n).toMeasure (cost c) π.toMeasure ∧
        ∀ᵐ z ∂π.toMeasure, z.2 ≤ z.1 := by
    obtain ⟨π, hπ, ho⟩ := hbox (truncate_density hp n) (truncate_density hq n)
      (truncate_cross μ ν h n) hc
    exact ⟨⟨π, hπ.toIsPlan.probability⟩, hπ, ho⟩
  choose π hπ ho using he
  refine ordered_optimal_limit (tendsto_truncateLaw hp) (tendsto_truncateLaw hq)
    hμ hν hC hπ (fun n => ?_) ho
  exact (hπ n).toIsPlan.integrable (K := truncation ι n) isCompact_Icc
    ((truncate_density hp n).ae_mem (measurableSet_truncation _))
    ((truncate_density hq n).ae_mem (measurableSet_truncation _))
    hC.choose_spec.continuous.continuousOn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
