module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Channel

/-! A finite distribution over actual stacks. Each stack uses its
own vacuum factors. Only after evaluating the stacks do we average
over the choice of the sampled rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Collision.Ring (Stack)
open Cloud (Stage)
open Replica.Free (Legs)

abbrev Ensemble := Stack →₀ ℝ

structure Average (D : Ensemble) : Prop where
  nonneg : 0 ≤ D
  mass : Cloud.sum D (fun _ => 1) = 1

def average (B : Finset ℝ) (f : ℝ → Ensemble) : Ensemble :=
  (B.card : ℝ)⁻¹ • ∑ r ∈ B, f r

def value (D : Ensemble) (ν : State) (z : UnitFn) (e : Bool) (k : ℕ) (v : ℝ × ℝ)
    (a : Stage) (P N : Legs) :=
  Cloud.sum D (fun S => channel ν z S e k v a P N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
end
