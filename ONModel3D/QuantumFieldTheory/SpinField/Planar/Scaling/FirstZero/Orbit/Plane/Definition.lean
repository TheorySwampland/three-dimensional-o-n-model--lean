module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Geometry

/-! Smeared readings on the selected tail and their separated limits
on the two sides of a plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (Wall)

def reflected (U : Tail) (ν : State) (z : UnitFn) (w : Wall) (P Q : List (Point 2)) :=
  list U ν z Q (P.map w.mirror)

def outside (U : Tail) (ν : State) (z : UnitFn) (w : Wall) (X Y : List (Point 2)) :=
  list U ν z (Y.map w.mirror ++ X) (X.map w.mirror ++ Y)

def Resolved (U : Tail) (ν : State) (z : UnitFn) (P N : List (Point 2)) : Prop :=
  Readout U ν z P N (joint U ν z P N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
