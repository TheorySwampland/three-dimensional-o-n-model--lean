module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Definition

/-! The mesh and point windows are taken first, followed by the outward return. -/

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
open Collision.Ring (factor)
open Collision.Projection (lead tail)

def continuum (U : Tail) (ν : State) (z : UnitFn) (Δ R : ℝ)
    (P N : List (Bool × Point 2)) : Matrix :=
  fun c i j l =>
    joint U ν z (replicate i 0 ++ replicate j tip ++ tags c P)
      (tags c N ++ replicate l (remote R)) / factor Δ R ^ l

def empty (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (s R : ℝ) :=
  Projection.coefficient k * contract k (lead s) (tail s) (continuum U ν z Δ R [] [])

def marked (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (s R : ℝ) (x y : Point 2) :=
  Projection.coefficient k * (∑ c : Bool, ∑ d : Bool, contract k (lead s) (tail s)
    (continuum U ν z Δ R [(c,x),(d,y)] [(!c,x),(!d,y)]))

def limit (q : Cycle) : Filter (ℝ × Stage) := q.far.curry (stage q.main : Filter Stage)

instance (q : Cycle) : (limit q).NeBot := by
  refine neBot_iff.mpr fun he => ?_
  have hf : ∀ᶠ _ in limit q, False := eventually_false_iff_eq_bot.mpr he
  exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
end
