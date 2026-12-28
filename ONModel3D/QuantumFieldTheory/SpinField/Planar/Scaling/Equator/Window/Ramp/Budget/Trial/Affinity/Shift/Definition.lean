module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Harmonic

/-! Pair tests unchanged by a common reversal at either end. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift

open Relay (turn)

abbrev Pair := SpinConfiguration 2 → SpinConfiguration 2 → ℝ

structure Test (U V : Finset Site) (F : Pair) : Prop where
  continuous : Continuous F.uncurry
  left : ∀ τ, DependsOn (fun σ => F σ τ) (U : Set Site)
  right : ∀ σ, DependsOn (F σ) (V : Set Site)
  neg_left : ∀ σ τ, F (turn (-1) σ) τ = F σ τ
  neg_right : ∀ σ τ, F σ (turn (-1) τ) = F σ τ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift
