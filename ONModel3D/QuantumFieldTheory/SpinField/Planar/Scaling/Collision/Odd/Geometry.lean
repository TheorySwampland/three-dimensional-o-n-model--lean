module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Definition

/-! The three possible interior words. In a removal with a shared
probe, the surviving leg must have the opposite replica tag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian Replica
open Collision.Ring (Stack)
open Harmonic.Spatial (point)
open Free (Legs)

def Inside (n : ℕ) (ε : ℝ) (p : Site) := ‖point n p‖ ≤ ε/8

structure Between (n : ℕ) (r : ℝ) (w : Site) : Prop where
  pos : 0 < r
  lower : r/2 ≤ ‖point n w‖
  upper : ‖point n w‖ ≤ 2*r

structure Clear (n : ℕ) (ε u : ℝ) (P N : Legs) : Prop where
  pos : 0 < u
  small : u ≤ ε
  left : ∀ i ∈ P, Inside n ε i.2
  right : ∀ j ∈ N, Inside n ε j.2
  plain : ∀ i ∈ P, ∀ j ∈ N, i.1 = j.1 → u/4 ≤ dist (point n i.2) (point n j.2)

def GateFit (n : ℕ) (ε u : ℝ) (P N : Legs) (X Y : List Site) : Prop :=
  Clear n ε u (P ++ Gate.pack X) (N ++ Gate.pack Y) ∧
    ∀ i ∈ P, i.1 = false

def Fit (S : Stack) (n : ℕ) (H B ε u : ℝ) (P N U V : Legs) (X Y : List Site) :=
  Ring.Passage n S.radius S.zone (level n H B u) ε u (P ++ U) (N ++ V) X Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
