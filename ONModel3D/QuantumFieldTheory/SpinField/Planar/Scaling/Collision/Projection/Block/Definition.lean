module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition

/-! Fold the two endpoint windows at fixed exterior labels. The remote
negative word is sampled independently in the remaining outer fold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Cloud (Stage spot)
open Collision.Ring (Stack)
open Replica.Free (Legs)

def block (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (a : Stage) (P N : Legs) :=
  fold (spot 0 a) 2 fun i => fold (spot Pole.tip a) (2*k+2) fun j =>
    S.read ν z a.2 (i ++ j ++ P) N

theorem field_block (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (a : Stage)
    (P N : Legs) :
    full ν z S k R a P N = fold (spot (Pole.remote R) a) (2*(k+2))
      (fun l => block ν z S k a P (N ++ l)) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
end
