module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Read

/-! Bilinear evaluation at the two positive endpoints. The remaining
legs, including the remote negative block, are still at specified
lattice sites. The separated probe sites may be chosen after the
finite family of stacks is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Filter
open Cloud (Stage cluster spot)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble Average Fits Budget Band combine draw)
open Replica.Free (Legs)
open NonGaussian.Harmonic.Spatial (point)

structure Clear (A : Band) (n : ℕ) (P N : Legs) : Prop where
  left : ∀ i ∈ P, point n i.2 ∈ A.set
  right : ∀ i ∈ N, point n i.2 ∈ A.set
  plain : ∀ i ∈ P, ∀ j ∈ N, i.1 = j.1 → A.ρ/4 ≤ dist (point n i.2) (point n j.2)

def raw (ν : State) (z : UnitFn) (S : Stack) (a : Stage) (P N : Legs) (i j l m : ℕ) :=
  draw (spot 0 a) i j fun u =>
    draw (spot Pole.tip a) l m fun w => S.read ν z a.2 (u ++ w ++ P) N

def product (k : ℕ) (v w : ℝ × ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  combine false 0 v fun i j => combine true k w (F i j)

def pair (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (v w : ℝ × ℝ)
    (a : Stage) (P N : Legs) := product k v w (raw ν z S a P N)

def both (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (k : ℕ) (v w : ℝ × ℝ)
    (a : Stage) (P N : Legs) :=
  Cloud.sum D fun S => pair ν z (useStack p S) k v w a P N

variable {ν : State} {z : UnitFn} {Δ : ℝ}

structure Joint (Q : Budget ν z Δ) (A : Band) (S : Stack) (D : Ensemble)
    (k d : ℕ) (v w : ℝ × ℝ) (V W : Bool → ℝ × ℝ) (E : ℝ) : Prop where
  prob : Average D
  fit : ∀ R ∈ D.support, Fits Q A R
  bound : ∀ p, ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
    Clear A a.2 P N → P.length+N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k (V p) (W p) a P N| ≤ E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
end
