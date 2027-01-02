module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Presence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Linked

/-! The price of an observed mixed difference is allowed to depend on any linked panel containing all the switched positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open scoped Classical

def IndexedPaid (f : Finset Site → ℝ) (H : ℝ) (V R : Finset Site) (Z B β ρ : ℝ) : Prop :=
  ∀ U ⊆ V, R ⊆ U → Linked H {0} U → ∀ X ⊆ U \ R,
    |difference f (V \ X) X / Z| ≤ B * β^U.card * ρ^X.card

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
