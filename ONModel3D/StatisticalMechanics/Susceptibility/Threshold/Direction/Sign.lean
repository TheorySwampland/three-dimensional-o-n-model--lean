module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading

/-! Parities of the inner magnetic readings. The spin operation negates
both real coordinates at once. The optional spatial operation reflects
one lattice coordinate about zero. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Synchronous (Reading)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

structure Signed (b : Bool) (d : Fin 3) (X : Reading) : Prop where
  spin : ∀ σ τ : SpinConfiguration 2, (∀ x, (τ x).val = -(σ x).val) → X τ = -X σ
  space : b = true → ∀ σ, X (σ ∘ axisReflection d 0) = -X σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
