module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Definition

/-! A symmetric pair of allocations and the equal allocation give
the two coordinates of a single endpoint. The multiplicity of the
middle term depends on the endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Cloud (Stage)
open Collision.Ring (Stack)
open Replica.Free (Legs)

def weight (e : Bool) : ℝ := if e then 1 else 2

def xRate (e : Bool) (α : ℝ) := if e then α else 2

def yRate (e : Bool) (α : ℝ) := if e then 2 else α

def last (e : Bool) (α : ℝ) := if e then 1 else α

def middle (e : Bool) (α : ℝ) := if e then α else 1

def advance (e : Bool) (α t : ℝ) := Terminal.Matrix.step (xRate e α) (yRate e α) t

def size (v : ℝ × ℝ) := |v.1| + |v.2|

def combine (e : Bool) (k : ℕ) (v : ℝ × ℝ) (F : ℕ → ℕ → ℝ) :=
  v.1 * (F (k+2) k + F k (k+2)) + weight e * v.2 * F (k+1) (k+1)

def channel (ν : State) (z : UnitFn) (S : Stack) (e : Bool) (k : ℕ) (v : ℝ × ℝ)
    (a : Stage) (P N : Legs) := combine e k v (read ν z S e a P N)

structure Rates (ν : State) (z : UnitFn) (Δ : ℝ) (b : ℕ → ℝ)
    (e : Bool) (k : ℕ) (α γ : ℝ) : Prop where
  nonneg : 0 ≤ α
  upper : α ≤ 2
  low : ∀ {c : ℝ}, 0 < c → Lower.Lowers ν z Δ c k γ
  mid : ∀ {c : ℝ}, 0 < c → Lower.Lowers ν z Δ c (k+1) (middle e α)
  high : ∀ {c : ℝ}, 0 < c → Lower.Lowers ν z Δ c (k+2) (last e α)
  excess : γ = 0 ∨ b (k+3) = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
end
