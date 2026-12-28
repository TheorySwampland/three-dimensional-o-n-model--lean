module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.General

/-! Each replica is normalized by its own number of remote labels.
Together these powers give the original unit of the full word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Cloud (Stage)
open Collision.Signal (Matrix contract)
open Pole (tip remote)
open List (replicate)
open Replica (tags)
open Collision.Ring (Gauge)
open Collision.Projection (lead tail)

export FirstZero.Orbit.Output (limit)

def continuumAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Gauge) (R : ℝ)
    (P N : List (Bool × Point 2)) : Matrix :=
  fun c i j l =>
    joint U ν z (replicate i 0 ++ replicate j tip ++ tags c P)
      (tags c N ++ replicate l (remote R)) / Γ.radial R ^ l

def emptyAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Gauge) (k : ℕ) (s R : ℝ) :=
  Projection.coefficient k * contract k (lead s) (tail s) (continuumAt U ν z Γ R [] [])

def markedAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Gauge) (k : ℕ) (s R : ℝ) (x y : Point 2) :=
  Projection.coefficient k * (∑ c : Bool, ∑ d : Bool, contract k (lead s) (tail s)
    (continuumAt U ν z Γ R [(c,x),(d,y)] [(!c,x),(!d,y)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
end
