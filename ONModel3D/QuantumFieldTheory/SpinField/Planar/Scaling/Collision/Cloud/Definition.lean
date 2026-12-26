module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Cluster

/-! Positive finite lattice windows in the magnetic unit. Repeated
occurrences of a window are sampled independently, including when
several legs end up at the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose)
open Collision.Ring (spinUnit)
open Removal (Test spin)

def smear (w : Dose) : Test := ∑ x ∈ w.support, w x • spin x

def lattice (ν : State) : Stable.Data Dose :=
  fun P N => Removal.value ν (P.map smear) (N.map smear)

def table (ν : State) (z : UnitFn) (n : ℕ) : Stable.Data Dose :=
  Stable.scaled (lattice ν) (fun _ => spinUnit z n) (fun _ => spinUnit z n)

def site (ν : State) (z : UnitFn) (n : ℕ) (P N : List Site) :=
  spinUnit z n ^ (P.length + N.length) * (siteMoment ν P N).re

def atom (i : Site) : Dose := Finsupp.single i 1

variable {I : Type}

def sum (w : I →₀ ℝ) (f : I → ℝ) : ℝ := ∑ x ∈ w.support, w x * f x

def sample : List (I →₀ ℝ) → (List I → ℝ) → ℝ
  | [], f => f []
  | w::l, f => sum w fun i => sample l fun p => f (i::p)

def Picks (L : List (I →₀ ℝ)) (p : List I) := List.Forall₂ (fun w i => i ∈ w.support) L p

def Pos (L : List (I →₀ ℝ)) := ∀ w ∈ L, 0 ≤ w

def Prob (w : I →₀ ℝ) : Prop := 0 ≤ w ∧ sum w (fun _ => 1) = 1

def Probability (L : List (I →₀ ℝ)) : Prop := ∀ w ∈ L, Prob w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
