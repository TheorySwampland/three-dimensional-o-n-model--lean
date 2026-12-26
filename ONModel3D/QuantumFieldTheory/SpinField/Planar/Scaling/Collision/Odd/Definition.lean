module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Pair

/-! The odd comparison uses one distinguished positive leg, or two
positive and one negative. All exterior labels are folded with the
same sign. Their average includes both assignments of each label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian QFTInfra.Foundation Replica
open Collision.Ring (Zone Stack factor)
open Harmonic.Spatial (point)
open Free (Legs)
open Probe (assign)

structure Outer (n : ℕ) (H B : ℝ) (d : ℕ) (P N : Legs) : Prop where
  pos : 0 < H
  large : H ≤ B
  lengthP : P.length + 3 ≤ d
  lengthN : N.length + 3 ≤ d
  left : ∀ i ∈ P, H ≤ ‖point n i.2‖
  right : ∀ i ∈ N, B ≤ ‖point n i.2‖
  plain : ∀ i ∈ P, ∀ j ∈ N, B/4 ≤ dist (point n i.2) (point n j.2)

structure Target (n : ℕ) (H B : ℝ) (d : ℕ) (P N : List Site) : Prop where
  pos : 0 < H
  large : H ≤ B
  lengthP : P.length + 3 ≤ d
  lengthN : N.length + 3 ≤ d
  left : ∀ i ∈ P, H ≤ ‖point n i‖
  right : ∀ i ∈ N, B ≤ ‖point n i‖
  plain : ∀ i ∈ P, ∀ j ∈ N, B/4 ≤ dist (point n i) (point n j)

structure Near (n : ℕ) (u : ℝ) (p q v : Site) : Prop where
  pos : 0 < u
  first : ‖point n p‖ ≤ u/8
  second : ‖point n q‖ ≤ u/8
  lower : u/2 ≤ ‖point n v‖
  upper : ‖point n v‖ ≤ 2*u

structure Centered (S : Stack) (H ε : ℝ) : Prop where
  pos : 0 < ε
  small : 16*ε ≤ H
  inner : ∀ j, ε ≤ S.radius j
  outer : ∀ j, 16*S.radius j ≤ H
  zone : ∀ j, ∀ x ∈ (S.zone j).region, S.radius j / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*S.radius j

def level (n : ℕ) (H B u : ℝ) (x : Site) := if H/2 ≤ ‖point n x‖ then B else u

def normal (Δ B : ℝ) (k : ℕ) := factor Δ B ^ k

def avg (P N : List Site) (F : Legs → Legs → ℝ) :=
  (∑ σ, ∑ τ, F (assign P σ) (assign N τ)) / 2^(P.length + N.length)

def folded (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (X Y : Legs) :=
  avg P N (fun U V => S.read ν z n (X ++ U) (Y ++ V)) / normal Δ B N.length

def single (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (p : Site) :=
  folded S ν z n Δ B P N [(true,p)] []

def triple (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (u : ℝ) (p q v : Site) :=
  folded S ν z n Δ B P N [(true,p),(true,q)] [(true,v)] / factor Δ u

def mixed (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (u : ℝ) (p q v : Site) :=
  folded S ν z n Δ B P N [(true,p),(false,q)] [(true,v)] / factor Δ u

def surplus (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Δ B : ℝ)
    (P N : List Site) (u : ℝ) (p q v : Site) :=
  folded S ν z n Δ B P N [(false,p),(false,q)] [(true,v)] / factor Δ u

def normalAt (Γ : Ring.Gauge) (B : ℝ) (k : ℕ) := Γ.rate B ^ k

def foldedAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (X Y : Legs) :=
  avg P N (fun U V => S.read ν z n (X ++ U) (Y ++ V)) / normalAt Γ B N.length

def singleAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (p : Site) :=
  foldedAt S ν z n Γ B P N [(true,p)] []

def tripleAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (u : ℝ) (p q v : Site) :=
  foldedAt S ν z n Γ B P N [(true,p),(true,q)] [(true,v)] / Γ.rate u

def mixedAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (u : ℝ) (p q v : Site) :=
  foldedAt S ν z n Γ B P N [(true,p),(false,q)] [(true,v)] / Γ.rate u

def surplusAt (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ)
    (P N : List Site) (u : ℝ) (p q v : Site) :=
  foldedAt S ν z n Γ B P N [(false,p),(false,q)] [(true,v)] / Γ.rate u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
