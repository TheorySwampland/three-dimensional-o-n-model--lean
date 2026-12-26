module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Expansion

/-! The two endpoints have total charges 2 and 2k+2. The remote
negative block has total charge 2(k+2). Sampling a folded block
uses independent sites and independent allocations to the two
replicas. The projection retains the binomial weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open QFTInfra.Foundation
open Cloud (Stage spot)
open Collision.Ring (Stack factor)
open Collision.Evolution (Ensemble)
open Replica.Free (Dose Legs)
open Replica.Probe (assign)
open Pole (tip remote)
open List (replicate)
open Terminal.Matrix (flow plusCoeff minusCoeff)

abbrev Reading := Legs → Legs → ℝ

def fold (x : Dose) (n : ℕ) (F : Legs → ℝ) :=
  Cloud.sample (replicate n x) fun p => (∑ σ, F (assign p σ)) / 2^p.length

def applyWord (x y u : Dose) (k : ℕ) (F : Legs → Legs → Legs → ℝ) :=
  fold u (2*(k+2)) fun l => fold x 2 fun i => fold y (2*k+2) fun j => F i j l

def full (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (a : Stage) : Reading :=
  fun P N => applyWord (spot 0 a) (spot tip a) (spot (remote R) a) k fun i j l =>
    S.read ν z a.2 (i ++ j ++ P) (N ++ l)

def field (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (v w : ℝ × ℝ)
    (a : Stage) : Reading :=
  fun P N => fold (spot (remote R) a) (2*(k+2)) fun l =>
    Coupled.pair ν z S k v w a P (N ++ l)

def left : ℝ × ℝ := (1,1)
def right (s : ℝ) : ℝ × ℝ := (1,(s^2)⁻¹)
def lead (s : ℝ) : ℝ × ℝ := (1,s)
def tail (s : ℝ) : ℝ × ℝ := (-1,s⁻¹)

def coefficient (k : ℕ) := ((2*k+2).choose (k+2) : ℝ) / 2^(2+(2*k+2))
def remoteWeight (d : ℕ) := ((2*d).choose d : ℝ) / 2^(2*d)
def unit (Δ R : ℝ) (k : ℕ) := factor Δ R ^ (2*(k+2))

def combined (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (k : ℕ) (R : ℝ)
    (a : Stage) : Reading :=
  fun P N => Cloud.sum D fun S => full ν z (Coupled.useStack p S) k R a P N

def scaleX (s T : ℝ) := Real.exp (-(2*s*T)) / plusCoeff s left
def scaleY (s T : ℝ) := Real.exp (-(2*s*T)) / minusCoeff s left
def scale (s T : ℝ) := scaleX s T * scaleY s T

def X (s T : ℝ) := scaleX s T • flow 2 (2*s^2) T left

def Y (s T : ℝ) (p : Bool) :=
  scaleY s T • flow (2*s^2) 2 (Coupled.time p (-T)) (right s)

def Proper (k : ℕ) (s : ℝ) :=
  0 < s ∧ s < 1 ∧ s^2 = 1 - ((k+2 : ℕ) : ℝ)⁻¹

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
end
