module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Average.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree

/-! A folded exterior has k positive legs and k+2 negative legs.
First the exterior stays away from the two ends, then its two groups
approach their respective endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open QFTInfra.Foundation
open List (replicate)
open Cloud (Stage points joint)
open Collision.Ring (Stack)
open Pole (tip)
open Collision.Evolution (read channel Band Fresh)

def folded (ν : State) (z : UnitFn) (S : Stack) (a : Stage)
    (P N : List (Point 2)) (v : ℝ × ℝ) :=
  Odd.exterior (points P a) (points N a) fun p n =>
    Odd.avg p n (channel ν z S false 0 v a)

def term (ν : State) (z : UnitFn) (P N : List (Point 2)) (i j : ℕ) :=
  Odd.blend (joint ν z) (replicate i 0) [] (replicate j 0) [] P N

def same (ν : State) (z : UnitFn) (P N : List (Point 2)) :=
  term ν z P N 2 0 + term ν z P N 0 2

def different (ν : State) (z : UnitFn) (P N : List (Point 2)) :=
  2 * term ν z P N 1 1

def Fits (A : Band) (P N : List (Point 2)) :=
  ∀ x ∈ P ++ N, x ∈ interior A.set

def Separated (A : Band) (P N : List (Point 2)) :=
  ∀ x ∈ P, ∀ y ∈ N, A.ρ/2 ≤ dist x y

def left (k : ℕ) (u : ℝ) := replicate k (u • tip)

def right (k : ℕ) (u : ℝ) := replicate (k+2) ((1-u) • tip)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
end
