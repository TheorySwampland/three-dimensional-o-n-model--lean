module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.General

/-! Each replica is normalized by its own number of remote labels.
Together these powers give the original unit of the full word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage)
open Collision.Signal (Matrix contract)
open Pole (tip remote)
open List (replicate)
open Replica (tags)
open Collision.Ring (Gauge homogeneous)
open Collision.Projection (lead tail)

def continuumAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Gauge) (R : ℝ)
    (P N : List (Bool × Point 2)) : Matrix :=
  fun c i j l =>
    joint U ν z (replicate i 0 ++ replicate j tip ++ tags c P)
      (tags c N ++ replicate l (remote R)) / Γ.radial R ^ l

def emptyAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Gauge) (k : ℕ) (s R : ℝ) :=
  Projection.coefficient k * contract k (lead s) (tail s) (continuumAt U ν z Γ R [] [])

def markedAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Gauge) (k : ℕ) (s R : ℝ) (x y : Point 2) :=
  Projection.coefficient k * (∑ c : Bool, ∑ d : Bool, contract k (lead s) (tail s)
    (continuumAt U ν z Γ R [(c,x),(d,y)] [(!c,x),(!d,y)]))

theorem continuum_power (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    continuumAt U ν z (homogeneous Δ) = continuum U ν z Δ := rfl

theorem empty_power (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    emptyAt U ν z (homogeneous Δ) = empty U ν z Δ := rfl

theorem marked_power (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    markedAt U ν z (homogeneous Δ) = marked U ν z Δ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
end
