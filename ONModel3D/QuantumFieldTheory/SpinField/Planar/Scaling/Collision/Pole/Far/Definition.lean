module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cap

/-! The remote negative point is on the bisector of the two marked
ends. Its physical distance is controlled using half its displacement
as the exterior scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open QFTInfra.Foundation
open Cloud (joint)
open Collision.Ring (factor)
open List (replicate)

def axis (i : Fin 3) : Point 2 := Pi.single i 1

def tip := axis 0

def remote (R : ℝ) := (1/2:ℝ) • tip + R • axis 1

def pure (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (R : ℝ) :=
  joint ν z (replicate k tip) (replicate k (remote R)) / factor Δ R ^ k

def far (ν : State) (z : UnitFn) (Δ : ℝ) (j : ℕ) (v : Point 2) (R : ℝ) :=
  joint ν z ([0,0] ++ replicate j tip) ([v] ++ replicate (j+1) (remote R)) /
    (powerKernel Δ 0 v * factor Δ R ^ (j+1))

def sum (Δ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :=
  factor Δ 2 ^ (k+1) *
    (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ((k+1).choose (j+1) : ℝ) *
      a j * b (k-j)) / 2^(k+(k+1))

def total (Δ : ℝ) (b : ℕ → ℝ) (k : ℕ) := sum Δ (fun j => b (j+1)) b k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
end
