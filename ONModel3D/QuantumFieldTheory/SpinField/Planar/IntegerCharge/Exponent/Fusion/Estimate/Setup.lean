module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Upper

/-! Physical costs for four ordered scales. Two points of a mediator
need not lie in the same direction. For the upper estimate the two
mediators may be on the very same shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Quad (d)
open Gram (physical g f b)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

abbrev Pair := Point 2 × Point 2
def ends (P : Pair) := [P.1,P.2]
def width (P : Pair) := d P.1 P.2
def green (Δ r : ℝ) := r ^ (-2 * Δ)
def cap (Δ r : ℝ) := 2 * green Δ r
def ratio (Δ H : ℝ) := 4 * H ^ (2 * Δ)
def left (Δ α C s : ℝ) (P : Pair) :=
  4*C * (green Δ s)^2 * (width P / s)^α
def right (Δ α C H t R : ℝ) (Q : Pair) :=
  4*C * (green Δ R)^2 * (width Q / R)^α * (2*H*t/R)^α

def Clear (r : ℝ) (P Q : Pair) : Prop :=
  r ≤ d P.1 Q.1 ∧ r ≤ d P.1 Q.2 ∧ r ≤ d P.2 Q.1 ∧ r ≤ d P.2 Q.2

def Double (ν : State) (z : UnitFn) (Δ α C : ℝ) : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ {P Q : Pair}, Clear r P Q →
    Quad.F ν z P.1 P.2 Q.1 Q.2 ≤ C * (green Δ r)^2 * (width P/r)^α * (width Q/r)^α

structure Book (ν : State) (z : UnitFn) (Δ α C : ℝ) : Prop where
  one : 1 ≤ C
  single : Quad.Single ν z Δ α C
  double : Double ν z Δ α C

structure Zone (H s t R : ℝ) (P Q T U : Pair) : Prop where
  scale : 1 ≤ H
  pos : 0 < s
  order : s ≤ t
  last : t ≤ R
  inner : P.1 ≠ P.2
  outer : Q.1 ≠ Q.2
  small : width P ≤ s/2
  cross : Clear R P Q
  anchor : d P.1 Q.1 ≤ H*R
  near : ∀ u ∈ ends T, s ≤ d P.1 u ∧ d P.1 u ≤ H*s
  mid : ∀ i ∈ ends U, t ≤ d P.1 i ∧ d P.1 i ≤ H*t
  far : ∀ w ∈ ends T ++ ends U, R ≤ d Q.1 w ∧ R ≤ d Q.2 w

def padded (ν : State) (z : UnitFn) : Gram.Table (Point 2)
  | [x,y], [u,v] => Quad.F ν z x y u v
  | p,n => physical ν z p n

def Strict (A : Gram.Table (Point 2)) (P Q T U : Pair) (a b' K L M : ℝ) :=
  a < K * g A P.1 T.1 ∧ f A P T < L ∧ f A Q U < M ∧
  (∀ i ∈ ends U, a * f A P (T.1,i) < b' * L) ∧ f A Q T < M ∧
  (∀ u ∈ ends T, ∀ i ∈ ends U, f A Q (u,i) < M ∧ f A Q (i,u) < M) ∧
  (∀ u ∈ ends T, g A P.1 u < a) ∧ (∀ i ∈ ends U, g A P.1 i < b')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
end
