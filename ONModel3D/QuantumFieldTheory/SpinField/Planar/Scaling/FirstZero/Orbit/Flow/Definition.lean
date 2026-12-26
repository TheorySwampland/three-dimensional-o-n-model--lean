module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Channel

/-! Three consecutive lowering rates with the same returning radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision
open Collision.Evolution (middle last)

structure Rates (q : Cycle) (ν : State) (z : UnitFn) (Δ : ℝ) (b : ℕ → ℝ)
    (e : Bool) (k : ℕ) (α γ : ℝ) : Prop where
  nonneg : 0 ≤ α
  upper : α ≤ 2
  low : ∀ {c : ℝ}, 0 < c → Layers.Lowers q ν z Δ c k γ
  mid : ∀ {c : ℝ}, 0 < c → Layers.Lowers q ν z Δ c (k+1) (middle e α)
  high : ∀ {c : ℝ}, 0 < c → Layers.Lowers q ν z Δ c (k+2) (last e α)
  excess : γ = 0 ∨ b (k+3) = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow
end
