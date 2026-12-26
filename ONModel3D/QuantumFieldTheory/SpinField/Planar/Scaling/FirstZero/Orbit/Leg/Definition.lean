module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Definition

/-! Odd projections with both lists read on one selected dyadic tail,
including the same choice at a remote point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage points)
open Pole (remote tip)
open Collision.Ring (factor)
open List (replicate)

def response (U : Tail) (ν : State) (z : UnitFn) (Δ R : ℝ) (A B P N : List (Point 2)) :=
  Odd.blend (Orbit.joint U ν z) A B [] [] P N / Odd.normal Δ R N.length

def responseAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (R : ℝ)
    (A B P N : List (Point 2)) :=
  Odd.blend (Orbit.joint U ν z) A B [] [] P N / Odd.normalAt Γ R N.length

def leg (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (y v : Point 2) :=
  Orbit.joint U ν z [0,0] [v,y] / powerKernel Δ 0 v

def Source (U : Tail) (ν : State) (z : UnitFn) (Δ H R ζ h B : ℝ) (d : ℕ)
    (X Y : List (Point 2)) (L : ℝ) :=
  ∀ᶠ a : Stage in (stage U : Filter Stage),
    Odd.Source ν z Δ H R ζ h B d a.2 (points X a) (points Y a) L

def packet (U : Tail) (ν : State) (z : UnitFn) (Δ B : ℝ) (X Y : List (Point 2))
    (v : Point 2) := response U ν z Δ B [0,0] [v] X Y / powerKernel Δ 0 v

def pure (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (R : ℝ) :=
  Orbit.joint U ν z (replicate k tip) (replicate k (remote R)) / factor Δ R ^ k

def far (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (j : ℕ) (v : Point 2) (R : ℝ) :=
  Orbit.joint U ν z ([0,0] ++ replicate j tip) ([v] ++ replicate (j+1) (remote R)) /
    (powerKernel Δ 0 v * factor Δ R ^ (j+1))

def legAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (y v : Point 2) :=
  Orbit.joint U ν z [0,0] [v,y] / Γ.kernel 0 v

def SourceAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (H R ζ h B : ℝ) (d : ℕ)
    (X Y : List (Point 2)) (L : ℝ) :=
  ∀ᶠ a : Stage in (stage U : Filter Stage),
    Odd.SourceAt ν z Γ H R ζ h B d a.2 (points X a) (points Y a) L

def packetAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (B : ℝ) (X Y : List (Point 2))
    (v : Point 2) := responseAt U ν z Γ B [0,0] [v] X Y / Γ.kernel 0 v

def pureAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (k : ℕ) (R : ℝ) :=
  Orbit.joint U ν z (replicate k tip) (replicate k (remote R)) / Γ.radial R ^ k

def farAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (j : ℕ) (v : Point 2) (R : ℝ) :=
  Orbit.joint U ν z ([0,0] ++ replicate j tip) ([v] ++ replicate (j+1) (remote R)) /
    (Γ.kernel 0 v * Γ.radial R ^ (j+1))

def probeAt (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (B : ℝ)
    (X Y : List (Point 2)) (v : Point 2) (a : Stage) :=
  Cloud.sum (Cloud.spot 0 a) fun p => Cloud.sum (Cloud.spot 0 a) fun q =>
    Cloud.sum (Cloud.spot v a) fun w =>
      Odd.averageTripleAt Ring.Stack.empty ν z a.2 Γ B (points X a) (points Y a) ‖v‖ p q w

def baseAt (Γ : Ring.Gauge) := 1 / (2 * Γ.rate (1/2))

structure UnitAt (Γ : Ring.Gauge) (y : Point 2) : Prop where
  norm : ‖y‖ = 1
  kernel : Γ.kernel 0 y = 1

def Admissible (Γ : Ring.Gauge) (K : ℝ) (v : Point 2) : Prop :=
  Γ.rate ‖v‖ ≤ K * Γ.kernel 0 v

open scoped Topology in
def approach (Γ : Ring.Gauge) (K : ℝ) : Filter (Point 2) :=
  𝓝[≠] 0 ⊓ Filter.principal {v | Admissible Γ K v}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
end
