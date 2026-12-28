module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Geometry

/-! Smeared readings on a moving sequence of free states and their separated limits
on the two sides of a plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Collision.Ring (Wall)

def reflected (U : Tail) (ν : Path) (z : UnitFn) (w : Wall) (P Q : List (Point 2)) :=
  list U ν z Q (P.map w.mirror)

def outside (U : Tail) (ν : Path) (z : UnitFn) (w : Wall) (X Y : List (Point 2)) :=
  list U ν z (Y.map w.mirror ++ X) (X.map w.mirror ++ Y)

def Resolved (U : Tail) (ν : Path) (z : UnitFn) (P N : List (Point 2)) : Prop :=
  Readout U ν z P N (joint U ν z P N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
end
