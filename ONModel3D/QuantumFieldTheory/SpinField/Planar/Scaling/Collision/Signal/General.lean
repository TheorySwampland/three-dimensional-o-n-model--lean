module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General

/-! Each replica is normalized by its own number of remote labels.
Together these powers give the original unit of the full word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter QFTInfra.Foundation
open Cloud (Stage cluster spot atom table joint)
open Pole (tip remote)
open List (replicate)
open Replica (tags)
open Replica.Free (Legs)
open Collision.Ring (Stack Gauge homogeneous)
open Collision.Projection (lead tail)


def bareAt (ν : State) (z : UnitFn) (Γ : Gauge) (R : ℝ) (a : Stage) (P N : Legs) : Matrix :=
  fun c i j l =>
    (table ν z a.2
      (replicate i (spot 0 a) ++ replicate j (spot tip a) ++ (tags c P).map atom)
      ((tags c N).map atom ++ replicate l (spot (remote R) a))).re / Γ.radial R ^ l

def endpointAt (ν : State) (z : UnitFn) (Γ : Gauge) (k : ℕ) (s R : ℝ) (a : Stage) :=
  Projection.mainAt ν z Γ Stack.empty k R (lead s) (tail s) a

def pairAt (ν : State) (z : UnitFn) (Γ : Gauge) (k : ℕ) (s R : ℝ)
    (a : Stage) (i j : Site) :=
  Probe.mark (Probe.mark (endpointAt ν z Γ k s R a) i) j [] []

theorem bare_power (ν : State) (z : UnitFn) (Δ : ℝ) :
    bareAt ν z (homogeneous Δ) = bare ν z Δ := rfl

theorem endpoint_power (ν : State) (z : UnitFn) (Δ : ℝ) :
    endpointAt ν z (homogeneous Δ) = endpoint ν z Δ := rfl

theorem pair_power (ν : State) (z : UnitFn) (Δ : ℝ) :
    pairAt ν z (homogeneous Δ) = pair ν z Δ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
end
