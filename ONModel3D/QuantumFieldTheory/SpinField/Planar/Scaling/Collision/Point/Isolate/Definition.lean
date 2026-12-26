module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Kernel

/-! Control a cluster near an extreme point while moving the remaining
distinct labels. The hypotheses refer only to a separating plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation
open Collision.Ring (Wall)

def Isolated (w : Wall) (x : Point 2) (U V : List (Point 2)) :=
  w.gap x < 0 ∧ ∀ y ∈ U ++ V, 0 < w.gap y

def Exterior (w : Wall) (U V : List (Point 2)) :=
  ∀ y ∈ U ++ V, 0 < w.gap y

def Interior (w : Wall) (P : List (Point 2)) :=
  ∀ y ∈ P, w.gap y < 0

def reflected (ν : State) (z : UnitFn) (w : Wall) (P Q : List (Point 2)) :=
  Spot.list ν z Q (P.map w.mirror)

def outside (ν : State) (z : UnitFn) (w : Wall) (U V : List (Point 2)) :=
  Spot.list ν z (V.map w.mirror ++ U) (U.map w.mirror ++ V)

def Resolved (ν : State) (z : UnitFn) (P N : List (Point 2)) : Prop :=
  Readout ν z P N (joint ν z P N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
