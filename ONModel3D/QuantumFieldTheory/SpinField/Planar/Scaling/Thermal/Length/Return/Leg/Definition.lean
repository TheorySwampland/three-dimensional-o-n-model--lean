module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Unit

/-! Projections along one mesh sequence. Both lists in a response
use the same free state, including at the distinguished point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage)
open Cloud (Stage points)
open Pole (remote tip)
open List (replicate)

export FirstZero.Orbit.Leg (baseAt UnitAt Admissible approach base_pos_at approach_le admissible)

def responseAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (R : ℝ)
    (A B P N : List (Point 2)) :=
  Collision.Odd.blend (joint U ν z) A B [] [] P N / Collision.Odd.normalAt Γ R N.length

def legAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (y v : Point 2) :=
  joint U ν z [0,0] [v,y] / Γ.kernel 0 v

def SourceAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (H R ζ h B : ℝ) (d : ℕ)
    (X Y : List (Point 2)) (L : ℝ) :=
  ∀ᶠ a : Stage in (stage U : Filter Stage),
    Collision.Odd.SourceAt (ν a.2) z Γ H R ζ h B d a.2 (points X a) (points Y a) L

def packetAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (B : ℝ) (X Y : List (Point 2))
    (v : Point 2) := responseAt U ν z Γ B [0,0] [v] X Y / Γ.kernel 0 v

def pureAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (k : ℕ) (R : ℝ) :=
  joint U ν z (replicate k tip) (replicate k (remote R)) / Γ.radial R ^ k

def farAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (j : ℕ) (v : Point 2) (R : ℝ) :=
  joint U ν z ([0,0] ++ replicate j tip) ([v] ++ replicate (j+1) (remote R)) /
    (Γ.kernel 0 v * Γ.radial R ^ (j+1))

def probeAt (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (B : ℝ)
    (X Y : List (Point 2)) (v : Point 2) (a : Stage) :=
  Cloud.sum (Cloud.spot 0 a) fun p => Cloud.sum (Cloud.spot 0 a) fun q =>
    Cloud.sum (Cloud.spot v a) fun w =>
      Collision.Odd.averageTripleAt Ring.Stack.empty (ν a.2) z a.2 Γ B (points X a) (points Y a) ‖v‖ p q w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
end
