module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample

/-! Average the exterior before applying the single-leg comparison.
Repeated short windows are allowed and their two copies are sampled
independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Collision.Ring (Stack)
open Replica.Free (Dose)
open Cloud (sample Picks Probability)

structure Exterior (n : ℕ) (H B : ℝ) (d : ℕ) (P N : List Dose) : Prop where
  plus : Probability P
  minus : Probability N
  target : ∀ p q, Picks P p → Picks N q → Target n H B d p q

def exterior (P N : List Dose) (F : List Site → List Site → ℝ) :=
  sample P (fun p => sample N (fun q => F p q))

def averageSingle (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Dose) (p : Site) :=
  exterior P N (fun X Y => single S ν z n Δ B X Y p)

def averageTriple (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Dose) (u : ℝ) (p q v : Site) :=
  exterior P N (fun X Y => triple S ν z n Δ B X Y u p q v)

def averageSingleAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Dose) (p : Site) :=
  exterior P N (fun X Y => singleAt S ν z n Γ B X Y p)

def averageTripleAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Dose) (u : ℝ) (p q v : Site) :=
  exterior P N (fun X Y => tripleAt S ν z n Γ B X Y u p q v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
