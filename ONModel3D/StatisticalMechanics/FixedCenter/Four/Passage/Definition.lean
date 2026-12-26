module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Observation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Mean

/-! Separate bounds for a low count with a small radius and for a high
count. Each bound is local to either the original site or the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def radius (C : ℝ) (j : Spot.Site V E) (x : Snapshot N V E) := Spot.level G C j x.1

def weight (a r : ℝ) := if r ≤ a then 5/a + 2*(1/r) else 0

def low (C a : ℝ) (j : Spot.Site V E) (x : Snapshot N V E) :=
  weight a (radius G C j x)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (u : E → ℝ)

def high (s B C : ℝ) (j : Spot.Site V E) (x : Snapshot N V E) :=
  2 * Spot.tail G u s B j x + 4 * (Spot.tail G u s B j x / radius G C j x)

def payment (s b C a : ℝ) (j : Spot.Site V E) (x : Snapshot N V E) :=
  high G u s (1/(2*b)) C j x + b⁻¹ * low G C a j x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end
