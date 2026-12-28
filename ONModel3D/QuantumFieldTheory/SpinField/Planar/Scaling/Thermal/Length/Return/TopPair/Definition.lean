module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Highest.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.General

/-! Normalize a remote column by the actual axial reading at its
radius. The uniform inequality is needed only on the return filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair

open Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Collision.Ring (Gauge)
open Pole (tip remote)
open List (replicate)
open Collision.Peak (allocation)

export FirstZero.Orbit.TopPair (RemoteBound)

def tableAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Gauge) (R : ℝ) (x y : Point 2) :=
  Leg.rankedAt U ν z Γ R 1 ![0,tip,x] (0 : Fin 3) y

def markAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Gauge) (R : ℝ) (d : ℕ) (x y : Point 2) (i : ℕ) :=
  joint U ν z (allocation d i ++ [x]) (y :: replicate d (remote R)) / Γ.radial R ^ d

def sameAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Gauge) (R : ℝ) (d : ℕ) (x y : Point 2) :=
  joint U ν z (replicate (d-2) tip ++ [x,y]) (replicate d (remote R)) / Γ.radial R ^ d *
  (joint U ν z ([0,0] ++ replicate d tip) ([x,y] ++ replicate d (remote R)) / Γ.radial R ^ d)

def responseAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Gauge) (R : ℝ) (d : ℕ) (x y : Point 2) :=
  Top.opposite (markAt U ν z Γ R d x y) (markAt U ν z Γ R d y x) - 2 * sameAt U ν z Γ R d x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair
end
