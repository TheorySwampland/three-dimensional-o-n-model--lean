module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Definition

/-! A marked site carries one leg on each sheet. The two choices of
orientation share the same exterior assignment and normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Collision.Ring (Stack)
open Replica.Free (Legs)

def marked (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (U V : Legs) (i : Site) :=
  ∑ c : Bool, folded S ν z n Δ B P N ((c,i)::U) ((!c,i)::V)

def markedAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (U V : Legs) (i : Site) :=
  ∑ c : Bool, foldedAt S ν z n Γ B P N ((c,i)::U) ((!c,i)::V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
