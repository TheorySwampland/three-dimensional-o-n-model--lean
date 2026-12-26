module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Repeat

/-! Compare arbitrary fixed or remote exterior words with a single
reference leg. The reference point has both norms equal to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter NonGaussian QFTInfra.Foundation
open Cloud (Stage cluster spot points joint)
open Collision.Odd (normal response)
open Harmonic.Spatial (point)

structure Unit (Δ : ℝ) (y : Point 2) : Prop where
  norm : ‖y‖ = 1
  kernel : powerKernel Δ 0 y = 1

def leg (ν : State) (z : UnitFn) (Δ : ℝ) (y v : Point 2) :=
  joint ν z [0,0] [v,y] / powerKernel Δ 0 v

def base (Δ : ℝ) := 1 / (2 * Ring.factor Δ (1/2))

structure Admits (H B : ℝ) (d : ℕ) (X Y : List (Point 2)) : Prop where
  pos : 0 < H
  large : H ≤ B
  lengthX : X.length + 3 ≤ d
  lengthY : Y.length + 3 ≤ d
  left : ∀ i ∈ X, H < ‖i‖
  right : ∀ i ∈ Y, B < ‖i‖
  plain : ∀ i ∈ X, ∀ j ∈ Y, B/4 < dist i j

def Source (ν : State) (z : UnitFn) (Δ H R ζ h B : ℝ) (d : ℕ)
    (X Y : List (Point 2)) (L : ℝ) :=
  ∀ᶠ a : Stage in (cluster : Filter Stage),
    Odd.Source ν z Δ H R ζ h B d a.2 (points X a) (points Y a) L

def packet (ν : State) (z : UnitFn) (Δ B : ℝ) (X Y : List (Point 2))
    (v : Point 2) := response ν z Δ B [0,0] [v] X Y / powerKernel Δ 0 v

def probe (ν : State) (z : UnitFn) (Δ B : ℝ) (X Y : List (Point 2))
    (v : Point 2) (a : Stage) :=
  Cloud.sum (spot 0 a) fun p => Cloud.sum (spot 0 a) fun q => Cloud.sum (spot v a) fun w =>
    Odd.averageTriple Ring.Stack.empty ν z a.2 Δ B (points X a) (points Y a) ‖v‖ p q w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
end
