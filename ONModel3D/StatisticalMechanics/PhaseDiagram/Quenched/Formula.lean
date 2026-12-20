module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.StationaryConditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Marginal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.RepresentativeLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Variational

/-! The first-order variational formula for the dyadic dilute tori.
The comparison holds at every real field parameter. Concavity is needed
only downstream, when four distinct spin coordinates are chosen.
See continuity/quenched.md (1) and continuity/marginal.md, lines 42–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

variable {N : ℕ+} {β : ℝ}

theorem Perturbation.tendsto_quotient (P : Perturbation N) (hβ : 0 < β) (x : ℝ) :
    Tendsto (fun n => P.quotient β (dyadicProjection (outer n)) (rate n) x)
      atTop (𝓝 (P.optimum β x)) := by
  let : Length.CompactMarginals N β := compactMarginals N hβ
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨ν,hν⟩ := P.exists_optimum (β := β) x
    exact P.eventually_lt_quotient ν.property.2.1 ν.property.1
      (P.tendsto_localValue_of_ergodic hβ x ν) (hb.trans_eq hν.symm)
  · intro b hb
    apply P.eventually_quotient_lt_of_limit β x b
    intro n hn hs μ ht hg hu
    obtain ⟨z,hz,hv⟩ := P.exists_limit_le_of_bound hβ ht hg x (P.le_optimum x)
    exact P.eventually_quotient_lt (conditionalLimit_of_stationary hβ ht hg) hβ hn hs hu hv
      (hz.trans_lt hb)

theorem formula (N : ℕ+) (hβ : 0 < β) : Formula N β :=
  fun P _ x _ => P.tendsto_quotient hβ x

theorem classifies (hN : 4 ≤ N.val) (hβ : 0 < β) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) := by
  let : Length.CompactMarginals N β := compactMarginals N hβ
  exact (formula N hβ).classifies hN hβ

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
