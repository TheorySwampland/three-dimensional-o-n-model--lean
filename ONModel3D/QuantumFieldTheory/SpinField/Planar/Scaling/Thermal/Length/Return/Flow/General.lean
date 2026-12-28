module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Channel

/-! A common capacity and price for the moving free states. The
geometric conditions on a stack are independent of the mesh and
continue to use the original layered plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter
open FirstZero.Orbit (Cycle)
open Collision.Evolution (Safe middle last)
open Collision.Ring (Gauge Stack)

structure BudgetAt (ν : Path) (z : UnitFn) (Γ : Gauge) where
  C : ℝ
  M : ℝ
  T : ℝ
  η : ℝ
  control : Control ν z Γ
  capacity : Return.Odd.CapacityAt ν z Γ C M
  large : 256 ≤ C
  total : 0 ≤ T
  leak : 0 < η
  small : η * T * Real.exp (8*T) ≤ 1/4
  tiny : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4

variable {ν : Path} {z : UnitFn} {Γ : Gauge}

structure FitsAt (Q : BudgetAt ν z Γ) (A : Evolution.Band) (S : Stack) : Prop where
  strong : S.StrongAt Γ Q.C Q.M Q.T Q.η
  safe : ∀ j, Safe A (S.radius j) (S.zone j)

def costAt (Q : BudgetAt ν z Γ) (A : Evolution.Band) (d : ℕ) :=
  Replica.Layer.penalty d Q.T * Q.M^2 * (32:ℝ)^(d+d) * max 1 (Γ.rate A.ρ)^d

namespace Flow

structure RatesAt (q : Cycle) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (b : ℕ → ℝ)
    (e : Bool) (k : ℕ) (α γ : ℝ) : Prop where
  nonneg : 0 ≤ α
  upper : α ≤ 2
  low : ∀ {c : ℝ}, 0 < c → Layers.LowersAt q ν z Γ c k γ
  mid : ∀ {c : ℝ}, 0 < c → Layers.LowersAt q ν z Γ c (k+1) (middle e α)
  high : ∀ {c : ℝ}, 0 < c → Layers.LowersAt q ν z Γ c (k+2) (last e α)
  excess : γ = 0 ∨ b (k+3) = 0

variable {ν : Path} {z : UnitFn} {α γ : ℝ} {Γ : Ring.Gauge} {q : Cycle}
    {b : ℕ → ℝ} {e : Bool} {k : ℕ}

def Ready (q : Cycle) (Q : BudgetAt ν z Γ) : Prop :=
  ∀ᶠ r in (q.radial : Filter ℝ), Γ.Comparable r Q.C

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
end
