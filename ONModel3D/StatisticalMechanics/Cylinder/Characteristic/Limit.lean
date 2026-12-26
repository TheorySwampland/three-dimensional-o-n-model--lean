module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Definition
import Mathlib.Tactic

/-! Characteristic functions of the oriented finite-volume readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

def Limit (N : ℕ+) (β ρ A : ℝ) (r R M : ℕ) [NeZero M] : Prop :=
  ∀ (S : Finset Label) (c : Full N S), Tendsto (fun L : ℕ+ =>
    ∫ p, test c (Reading.Z S A (Mixture.sample r p)) ∂Mixture.prism N L β (M*L.val))
      Shape.widths (𝓝 (Real.exp (-variance ρ r R c / 2) : ℂ))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
