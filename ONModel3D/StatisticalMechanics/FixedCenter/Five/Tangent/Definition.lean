module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Box
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Definition

/-! Reference log density of the replica tables conditional on the readings. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Linear Angular

variable {V E κ : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype κ]

/-- Log Jacobian and the Gaussian observation term at one coordinate. -/
def noise (b d σ A z : ℝ) : ℝ :=
  Real.log (speed b d z) - (radius b d z - A) ^ 2 / (2 * σ ^ 2)

/-- Contribution of one replica to the conditional reference log density. -/
def logCopy (u v : E → V) (J : E → ℝ) (b : ℝ) (d : V → ℝ) (σ : ℝ) (A z : V → ℝ) : ℝ :=
  F u v J 0 (decode b d z) + F u v J 0 (d - decode b d z) +
    ∑ i, noise b (d i) σ (A i) (z i)

/-- Terms independent of the replica coordinates are omitted. -/
def H (u v : E → V) (J : E → ℝ) (b : ℝ) (d : V → ℝ) (σ : κ → ℝ)
    (A : κ → V → ℝ) (z : κ × V → ℝ) : ℝ :=
  ∑ c, logCopy u v J b d (σ c) (A c) (replica z c)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
