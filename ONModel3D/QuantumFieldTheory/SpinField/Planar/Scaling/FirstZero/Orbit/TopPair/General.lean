module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.General

/-! Normalize a remote column by the actual axial reading at its
radius. The uniform inequality is needed only on the return filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (Gauge homogeneous)
open Pole (tip remote)
open List (replicate)
open Collision.Peak (allocation)

def RemoteBound (Γ : Gauge) (R : ℝ) : Prop :=
  ∀ {x : Point 2}, ‖x‖ ≤ 2 → Γ.kernel x (remote R) ≤ 16 * Γ.radial R

def tableAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Gauge) (R : ℝ) (x y : Point 2) :=
  Leg.rankedAt U ν z Γ R 1 ![0,tip,x] (0 : Fin 3) y

def markAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Gauge) (R : ℝ) (d : ℕ) (x y : Point 2) (i : ℕ) :=
  joint U ν z (allocation d i ++ [x]) (y :: replicate d (remote R)) / Γ.radial R ^ d

def sameAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Gauge) (R : ℝ) (d : ℕ) (x y : Point 2) :=
  joint U ν z (replicate (d-2) tip ++ [x,y]) (replicate d (remote R)) / Γ.radial R ^ d *
  (joint U ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / Γ.radial R ^ d)

def responseAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Gauge) (R : ℝ) (d : ℕ) (x y : Point 2) :=
  Top.opposite (markAt U ν z Γ R d x y) (markAt U ν z Γ R d y x) - 2 * sameAt U ν z Γ R d x y

theorem table_power (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    tableAt U ν z (homogeneous Δ) = table U ν z Δ := rfl

theorem mark_power (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    markAt U ν z (homogeneous Δ) = mark U ν z Δ := rfl

theorem same_power (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    sameAt U ν z (homogeneous Δ) = same U ν z Δ := rfl

theorem response_power (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    responseAt U ν z (homogeneous Δ) = response U ν z Δ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
end
