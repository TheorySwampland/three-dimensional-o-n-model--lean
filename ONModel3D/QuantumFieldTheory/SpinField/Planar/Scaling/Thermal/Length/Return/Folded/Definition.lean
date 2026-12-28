module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Definition

/-! The two ways to distribute a positive pair at the origin, using the
selected mesh state for both replica legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded

open Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open List (replicate)

def term (U : Tail) (ν : Path) (z : UnitFn) (P N : List (Point 2)) (i j : ℕ) :=
  Collision.Odd.blend (joint U ν z) (replicate i 0) [] (replicate j 0) [] P N

def same (U : Tail) (ν : Path) (z : UnitFn) (P N : List (Point 2)) :=
  term U ν z P N 2 0 + term U ν z P N 0 2

def different (U : Tail) (ν : Path) (z : UnitFn) (P N : List (Point 2)) :=
  2 * term U ν z P N 1 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded
end
