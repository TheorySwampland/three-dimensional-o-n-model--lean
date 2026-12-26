module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row

/-! Linear readings of the extra probe sites. The two-site cost
contains the subtraction of the two bare edges. It is evaluated
before any positivity or size estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (Stack avg factor spinUnit)
open Collision.Projection (Reading probeSites)
open Replica.Free (Legs Dose)
open scoped Classical

def extra (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (P N : Legs) : Reading :=
  fun U V => S.read ν z n (U ++ P) (V ++ N)

def mark (F : Reading) (i : Site) : Reading :=
  fun P N => ∑ c : Bool, F ((c,i)::P) ((!c,i)::N)

def read (W : Peak.Windows) (n : ℕ) (F : Reading) :=
  avg n W.g W.r fun i => mark F i [] []

def apply (W : Peak.Windows) (n : ℕ) (F : Reading) : Reading :=
  fun P N => avg n W.f W.r (fun i => mark F i P N)

def dipole (F : Reading) (i j : Site) (c d : Bool) :=
  (F [(c,i)] [(d,j)] + F [(d,j)] [(c,i)]) / 2

def pair (G : ℝ) (F : Reading) (i j : Site) :=
  let D := dipole F i j
  (∑ c : Bool, ∑ d : Bool, F [(c,i),(d,j)] [(!c,i),(!d,j)]) / 4 +
    (F [(true,i),(false,i)] [(true,j),(false,j)] +
      F [(true,j),(false,j)] [(true,i),(false,i)]) / 2 / 2 -
    2 * G * ((D true true + D false false - D true false - D false true) / 2) +
    G ^ 2 * F [] []

def triple (F : Reading) (i j k : Site) :=
  (∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
    F [(c,i),(d,j),(e,k)] [(!c,i),(!d,j),(!e,k)]) / 8

def near (W : Peak.Windows) (n : ℕ) (η : ℝ) :=
  (probeSites W n ×ˢ probeSites W n).filter fun ij =>
    dist (point n ij.1) (point n ij.2) ≤ η

def far (W : Peak.Windows) (n : ℕ) (η : ℝ) :=
  (probeSites W n ×ˢ probeSites W n ×ˢ probeSites W n).filter
    (Replica.Response.apart (near W n η))

def price (W : Peak.Windows) (n : ℕ) (G : Site → Site → ℝ) (η K : ℝ) (F : Reading) :=
  12 * ((∑ ij ∈ near W n η, pair (G ij.1 ij.2) F ij.1 ij.2) / (probeSites W n).card^2) +
    K⁻¹ * 8 * ((∑ a ∈ far W n η, triple F a.1 a.2.1 a.2.2) / (probeSites W n).card^3)

def dose (W : Peak.Windows) (z : UnitFn) (n : ℕ) : Dose :=
  (2 * spinUnit z n ^ 2) • Cloud.cube n W.g W.r

def toll (W : Peak.Windows) (R : ℝ) (n : ℕ) (i : Site) :=
  if dist (point n i) (Pole.remote R) ≤ W.r then R else W.r

def height (W : Peak.Windows) (Δ : ℝ) := max 1 (factor Δ W.r)

structure Ends (W : Peak.Windows) (R c : ℝ) (n : ℕ) (k : ℕ) (P N : Legs) : Prop where
  pos : ∀ l ∈ P, ∃ e : Bool, dist (point n l.2) (Vertical.center e) ≤ c
  neg : ∀ l ∈ N, dist (point n l.2) (Pole.remote R) ≤ W.r
  lengths : P.length = 2*(k+2) ∧ N.length = 2*(k+2)

def Paid (W : Peak.Windows) (n : ℕ) (G : Site → Site → ℝ) (η K u : ℝ) (F H : Reading) :=
  0 ≤ F [] [] ∧
    |read W n F| ≤ (K + (4*u)⁻¹) * F [] [] + u * price W n G η K H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
end
