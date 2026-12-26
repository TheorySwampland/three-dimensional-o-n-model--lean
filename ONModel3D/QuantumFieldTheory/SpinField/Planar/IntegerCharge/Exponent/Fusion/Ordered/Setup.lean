module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup

/-! Four ordered scales. A shell only has to contain its two labelled
points. The two labels need not have any prescribed relative angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Quad (d)
open Gram (physical g f b)
open Estimate
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

def fee (Δ α p s : ℝ) := (green Δ s)^2 * (p/s)^α

def spread (H : ℝ) := 4 * H^2
def cut (H s : ℝ) := s/(2*H)
def Gap (H p s : ℝ) := 16*H^2*p ≤ s

structure Shell (H p : ℝ) (P : Pair) : Prop where
  base : 1 ≤ H
  pos : 0 < p
  sep : P.1 ≠ P.2
  band : ∀ x ∈ ends P, p/H ≤ d 0 x ∧ d 0 x ≤ H*p

def Shape (H : ℝ) (P : Pair) := Shell H 1 P

def value (ν : State) (z : UnitFn) (P Q : Pair) := Quad.F ν z P.1 P.2 Q.1 Q.2

def m (ν : State) (z : UnitFn) (α r : ℝ) (P Q : Pair) :=
  r^(-α) * value ν z (r • P) Q

def combo (ν : State) (z : UnitFn) (α p s t q : ℝ) (P T U Q : Pair) :=
  m ν z α (p/s) P T * m ν z α (s/t) T U * m ν z α (t/q) U Q

def normed (A : Gram.Table (Point 2)) (Δ α p s t q : ℝ) (P T U Q : Pair) :=
  Gram.entry A (p • P) (q • Q) (s • T) (t • U) /
    (fee Δ α p q * (green Δ s)^2 * (green Δ t)^2)

def Budget (Δ α H C B : ℝ) :=
  1 ≤ B ∧
  (∀ {p s : ℝ} {P : Pair}, Shell H p P → 0 < s →
    left Δ α C (cut H s) P ≤ B * fee Δ α p s) ∧
  (∀ {t q : ℝ} {Q : Pair}, Shell H q Q → 0 < t →
    right Δ α C (spread H) (cut H t) (cut H q) Q ≤ B * fee Δ α t q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
end
