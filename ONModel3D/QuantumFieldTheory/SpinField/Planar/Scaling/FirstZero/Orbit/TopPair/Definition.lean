module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition

/-! The two marked readings on a common sample with a remote block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (factor)
open Pole (tip remote)
open List (replicate)
open Collision.Peak (allocation)

def table (U : Tail) (ν : State) (z : UnitFn) (Δ R : ℝ) (x y : Point 2) :=
  Leg.ranked U ν z Δ R 1 ![0,tip,x] (0 : Fin 3) y

def mark (U : Tail) (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) (i : ℕ) :=
  joint U ν z (allocation d i ++ [x]) (y :: replicate d (remote R)) / factor Δ R ^ d

def same (U : Tail) (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) :=
  joint U ν z (replicate (d-2) tip ++ [x,y]) (replicate d (remote R)) / factor Δ R ^ d *
  (joint U ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / factor Δ R ^ d)

def response (U : Tail) (ν : State) (z : UnitFn) (Δ R : ℝ) (d : ℕ) (x y : Point 2) :=
  Top.opposite (mark U ν z Δ R d x y) (mark U ν z Δ R d y x) - 2 * same U ν z Δ R d x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
end
