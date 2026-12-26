module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Endpoint transport uses a single reflection through the middle of
the unit slab. Only the auxiliary shells and the separating plane
have to align with the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open QFTInfra.Foundation
open Cloud (Stage)
open Lower (wall window)
open Pole (tip)
open Replica.Free (mirrorLegs)
open NonGaussian.Harmonic.Spatial (unit)

def center (b : Bool) : Point 2 := if b then tip else 0

def inward (b : Bool) : Point 2 := if b then -tip else tip

def ringAt (b : Bool) (Δ r : ℝ) := Ring.shell Δ (center b) (inward b) r

def barrier (b : Bool) (c : ℝ) : Ring.Wall :=
  if b then ⟨0,1-c,false⟩ else wall c

def Dyadic (r : ℝ) := ∃ m : ℕ, r = unit m

def middle (n : ℕ) : ℤ := 2^n

def flip (n : ℕ) := QFTInfra.LatticeMaximalCorrelation.axisReflection 0 (middle n)

def imageTerm (n : ℕ) (u : Cloud.Term) : Cloud.Term :=
  (mirrorLegs 0 (middle n) u.1,mirrorLegs 0 (middle n) u.2)

def reflect (n : ℕ) (V : Cloud.Vector) :=
  Cloud.act (fun u => Cloud.pure (imageTerm n u)) V

def Allowed (ν : State) (z : UnitFn) (b : Bool) (c K : ℝ) (a : Stage) (f : Form) :=
  ∀ V : Cloud.Vector, Cloud.held (Ring.side 0 ((barrier b c).height a.2) (!(barrier b c).above)) V →
    (f V)^2 ≤ Cloud.inner ν z a.2 0 ((barrier b c).height a.2) V V * K

def target (x : Replica.Free.Dose) (i j : ℕ) (m n : ℝ) :=
  m • Cloud.power x (i-1) (j+1) + n • Cloud.power x (i+1) (j-1)

def marked (b : Bool) (Δ r : ℝ) (a : Stage) (i j : ℕ) :=
  Cloud.raise (window (ringAt b Δ r) a.2) (Cloud.power (Cloud.spot (center b) a) i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
end
