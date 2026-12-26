module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix

/-! Uniform separation for endpoint insertions. All ordinary exterior
legs stay in the band. The other endpoint can also carry positive
legs. A new innermost shell is chosen after the old stack is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter QFTInfra.Foundation
open Cloud (Stage spot power)
open Collision.Ring (Stack Capacity Zone factor)
open Vertical (center ringAt Form)
open Replica.Free (Legs)
open NonGaussian.Harmonic.Spatial (point)

structure Band where
  ρ : ℝ
  set : Set (Point 2)
  pos : 0 < ρ
  small : ρ ≤ 1/4
  time : ∀ x ∈ set, ρ ≤ x 0 ∧ x 0 ≤ 1-ρ

structure Budget (ν : State) (z : UnitFn) (Δ : ℝ) where
  C : ℝ
  M : ℝ
  T : ℝ
  η : ℝ
  regular : Regular ν z Δ
  grid : GridLimit ν z (powerKernel Δ)
  capacity : Capacity ν z Δ C M
  large : 256 ≤ C
  total : 0 ≤ T
  leak : 0 < η
  small : η * T * Real.exp (8*T) ≤ 1/4
  tiny : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4

variable {ν : State} {z : UnitFn} {Δ : ℝ}

structure Safe (A : Band) (r : ℝ) (D : Zone) : Prop where
  apart : ∀ x ∈ A.set, ∀ y ∈ D.region, r/4 ≤ dist x y
  band : ∀ x ∈ D.region, r/2 ≤ x 0 ∧ x 0 ≤ 1-r/2
  away : ∀ x ∈ A.set, ∀ y ∈ D.region, A.ρ/2 ≤ dist x y

structure Fits (Q : Budget ν z Δ) (A : Band) (S : Stack) : Prop where
  strong : S.Strong Δ Q.C Q.M Q.T Q.η
  safe : ∀ j, Safe A (S.radius j) (S.zone j)

structure Room (A : Band) (S : Stack) (c : ℝ) : Prop where
  pos : 0 < c
  width : 16*c ≤ A.ρ
  inner : ∀ j, 16*c ≤ S.radius j

structure Fresh (A : Band) (e : Bool) (c : ℝ) (n : ℕ) (P N : Legs) : Prop where
  left : ∀ l ∈ P, point n l.2 ∈ A.set ∨ dist (point n l.2) (center (!e)) ≤ c
  right : ∀ l ∈ N, point n l.2 ∈ A.set
  plain : ∀ i ∈ P, ∀ j ∈ N, i.1 = j.1 → A.ρ/4 ≤ dist (point n i.2) (point n j.2)

def add (S : Stack) (e : Bool) (Δ t r : ℝ) := S.push r (ringAt e Δ r) t

def test (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (P N : Legs) : Form where
  toFun := Cloud.test ν z n (S.field z n) Finset.univ P N
  map_add' := Cloud.test_add ν z n (S.field z n) Finset.univ P N
  map_smul' := Cloud.test_smul ν z n (S.field z n) Finset.univ P N

def read (ν : State) (z : UnitFn) (S : Stack) (e : Bool) (a : Stage) (P N : Legs) (i j : ℕ) :=
  test ν z S a.2 P N (power (spot (center e) a) i j)

def cost (Q : Budget ν z Δ) (A : Band) (d : ℕ) :=
  Replica.Layer.penalty d Q.T * Q.M^2 * (32:ℝ)^(d+d) * max 1 (factor Δ A.ρ)^d

def step (ν : State) (z : UnitFn) (S : Stack) (e : Bool) (a : Stage) (P N : Legs)
    (i j : ℕ) (m n t : ℝ) :=
  read ν z S e a P N i j + t * (m * read ν z S e a P N (i-1) (j+1) +
    n * read ν z S e a P N (i+1) (j-1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
end
