module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Path
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Definition

/-! The root bridge bound for Selector, plateau/hit.md (1) and plateau/tube.md (6).
The total mass of the bridge is `2 / N`, so the probability in (1) is multiplied by
`2 / N` as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (point corner)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Mass of the paths from `x` to itself which spend time in `S`. -/
def weight (h : Threshold.BoundaryState β ν) (i j : Fin N) (x : Site) (S : Finset Site) (k : ℕ) : ℝ :=
  let p := dyadicProjection k
  (Circle.path Prod.fst (torusTarget p) (Circle.strength h k) i j (p x) (p x)).real
    {T | ¬∀ s ∈ S, T (p s) = 0}

/-- The upper estimate, uniform over all translates and separated roots. -/
def TubeBound (h : Threshold.BoundaryState β ν) (i j : Fin N) : Prop :=
  ∀ D d ε : ℝ, 0 < d → 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ η : ℝ, 0 < η →
    ∀ᶠ R : ℕ in atTop, ∀ (z : Space) (x : Site), ‖point R x - z‖ ≤ D → d ≤ ‖point R x - z‖ →
      ∀ S : Finset Site, (∀ s ∈ S, ∀ a, Tube.low z δ a ≤ point R s a ∧ point R s a ≤ Tube.high z δ a) →
        ∀ᶠ k in atTop, weight h i j x S k / double i j ν R ≤
          Chain.coefficient i j ν R * ((1 + ε) * (√δ / Real.log (1 / δ)) * ‖point R x - z‖⁻¹ ^ 2) + η

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
