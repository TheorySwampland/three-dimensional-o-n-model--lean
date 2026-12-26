module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Rate

/-! A single distribution of physical stacks is tested with the
prescribed signs and also with every dose replaced by its magnitude.
The latter pays for the probe error in the former. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Filter
open Cloud (Stage cluster)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open scoped Topology

def Ring.Stack.absolute (S : Stack) : Stack :=
  ⟨S.length,S.radius,S.zone,fun j => |S.dose j|⟩

namespace Coupled

open Collision.Evolution (average Ensemble Average Fits Budget Band Fresh channel)

def useStack (p : Bool) (S : Stack) := if p then S.absolute else S

def time (p : Bool) (t : ℝ) := if p then |t| else t

def value (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (e : Bool) (k : ℕ)
    (v : ℝ × ℝ) (a : Stage) (P N : Legs) :=
  Cloud.sum D (fun S => channel ν z (useStack p S) e k v a P N)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

structure Result (Q : Budget ν z Δ) (A : Band) (S : Stack) (D : Ensemble)
    (e : Bool) (k d : ℕ) (v : ℝ × ℝ) (w : Bool → ℝ × ℝ) (E L : ℝ) : Prop where
  prob : Average D
  fit : ∀ R ∈ D.support, Fits Q A R
  spent : ∀ R ∈ D.support, R.total Q.M = L + S.total Q.M
  bound : ∀ p, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
    Fresh A e c a.2 P N → P.length+N.length ≤ d →
      |value p D ν z e k v a P N - channel ν z (useStack p S) e k (w p) a P N| ≤ E

end Coupled
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
