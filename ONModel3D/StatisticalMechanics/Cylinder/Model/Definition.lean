module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Haar
public import Mathlib.LinearAlgebra.Trace

/-! The character test on the stabilizer, with a fixed insertion
on the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

def K (R : Action N d) (g : GroupO N) (A : Module.End ℂ (Carrier d)) (f : H N → ℂ) : ℂ :=
  ∫ h : H N, conj (LinearMap.trace ℂ _ (R (g * h.val) * A)) * f h ∂haar (H N)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
