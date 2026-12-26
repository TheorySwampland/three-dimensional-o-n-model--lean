module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror

/-! A field and its mirror share a level. Their combined cost is
charged once per side, with the original separate vacuum factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose Legs edge mirrorDose mirrorLegs)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {K : Type}

def twin (i : Fin 3) (k : ℤ) (f : K → Dose) (j : K) := mirrorDose i k (f j) + f j

def twice (m : K → ℝ) (j : K) := 2 * m j

structure Across (ν : State) (i : Fin 3) (k : ℤ) (f : K → Dose) (A : ℝ) (B : K → ℝ) : Prop where
  disjoint : ∀ j l, ∀ x, f j x ≠ 0 → f l (axisReflection i k x) = 0
  apart : ∀ j l, ∀ x y, f j x ≠ 0 → f l y ≠ 0 →
    edge ν (axisReflection i k x) y ≤ A * B l / 4

def outerMass (ν : State) (i : Fin 3) (k : ℤ) (f : K → Dose)
    (s : Finset K) (P N : Legs) :=
  Free.physical ν (total (twin i k f) s) (mirrorLegs i k N ++ P) (mirrorLegs i k P ++ N) /
    vacuum ν f s ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
end
