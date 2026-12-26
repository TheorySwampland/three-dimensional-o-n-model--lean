module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Definition

/-! Reflected pairs at the magnetic normalization. The inner word
is written in its physical position, before reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Replica
open Free (Dose Legs mirrorLegs)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

def side (i : Fin 3) (k : ℤ) (above : Bool) : Set Site :=
  if above then {x | k ≤ 2 * x i} else {x | 2 * x i ≤ k}

def inside (W : Set Site) (P N : Legs) : Prop :=
  (∀ x ∈ P, x.2 ∈ W) ∧ (∀ x ∈ N, x.2 ∈ W)

def gram (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ)
    (U V P N : Legs) : ℝ :=
  spinUnit z n ^ (U.length + V.length + (P.length + N.length)) *
    Free.physical ν 0 (mirrorLegs i k V ++ P) (mirrorLegs i k U ++ N)

variable {K : Type}

def exterior (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ)
    (f : K → Dose) (s : Finset K) (P N : Legs) :=
  spinUnit z n ^ (2 * (P.length + N.length)) * Layer.outerMass ν i k f s P N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
