module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Binomial

/-! After the endpoint transfer no shell remains. The empty stack
factors by replica. Allocate the remote block last and retain every
occurrence of the two marked sites in its actual layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter QFTInfra.Foundation
open Cloud (Stage cluster spot atom table joint)
open Pole (tip remote)
open List (replicate)
open Replica (tags)
open Replica.Free (Legs)
open Collision.Ring (Stack factor)
open Collision.Projection (lead tail)

abbrev Matrix := Bool → ℕ → ℕ → ℕ → ℝ

def bare (ν : State) (z : UnitFn) (Δ R : ℝ) (a : Stage) (P N : Legs) : Matrix :=
  fun c i j l =>
    (table ν z a.2
      (replicate i (spot 0 a) ++ replicate j (spot tip a) ++ (tags c P).map atom)
      ((tags c N).map atom ++ replicate l (spot (remote R) a))).re / factor Δ R ^ l

def continuum (ν : State) (z : UnitFn) (Δ R : ℝ)
    (P N : List (Bool × Point 2)) : Matrix :=
  fun c i j l =>
    joint ν z (replicate i 0 ++ replicate j tip ++ tags c P)
      (tags c N ++ replicate l (remote R)) / factor Δ R ^ l

def couple (k : ℕ) (v w : ℝ × ℝ) (F : Matrix) (l m : ℕ) :=
  Coupled.product k v w fun i j p q => F true i p l * F false j q m

def contract (k : ℕ) (v w : ℝ × ℝ) (F : Matrix) :=
  (∑ l ∈ Finset.range (2*(k+2)+1),
    ((2*(k+2)).choose l : ℝ) * couple k v w F l (2*(k+2)-l)) / 2^(2*(k+2))

def scale (k : ℕ) := Projection.coefficient k * Projection.remoteWeight (k+2)

def endpoint (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (s R : ℝ) (a : Stage) :=
  Projection.main ν z Δ Stack.empty k R (lead s) (tail s) a

def pair (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (s R : ℝ)
    (a : Stage) (i j : Site) :=
  Probe.mark (Probe.mark (endpoint ν z Δ k s R a) i) j [] []

def empty (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (s R : ℝ) :=
  Projection.coefficient k * contract k (lead s) (tail s) (continuum ν z Δ R [] [])

def marked (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (s R : ℝ) (x y : Point 2) :=
  Projection.coefficient k * (∑ c : Bool, ∑ d : Bool, contract k (lead s) (tail s)
    (continuum ν z Δ R [(c,x),(d,y)] [(!c,x),(!d,y)]))

def limit : Filter (ℝ × Stage) := (atTop : Filter ℝ).curry cluster

instance : limit.NeBot := by
  refine neBot_iff.mpr fun he => ?_
  have hf : ∀ᶠ _ in limit, False := eventually_false_iff_eq_bot.mpr he
  exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
end
