module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Definition

/-! The affinity of the field and the zero field on one bridge, plateau/affinity.md
(2), in the units of the unnormalized window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open MeasureTheory
open LayerBridge.Capacity (exchange)

/-- On every finite ferromagnetic graph the relative weights of the field and of the
zero field differ by at most `t ^ 2 / 2` times the deficit, in the squared Hellinger
distance on one bridge. -/
def Affinity (N : ℕ+) : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (u v : E → I) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (i j : Fin N), i ≠ j → ∀ (S : Finset I) (f : I → ℝ), (∀ x, 0 ≤ f x) →
      ∀ t : ℝ, 0 ≤ t →
        ∫ q, (√(ratio (graph u v J hJ) i S f t q) - 1) ^ 2 ∂bridge (graph u v J hJ) i S f ≤
          t ^ 2 / 2 * deficit (gibbs (N := N) (exchange u v J)) i j S f

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
