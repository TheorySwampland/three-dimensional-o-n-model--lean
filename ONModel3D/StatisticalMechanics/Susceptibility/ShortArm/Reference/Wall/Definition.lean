module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive.Pair

/-! The periodic wall estimate used before restricting to a box. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall

open Filter PhaseDiagram.Threshold PhaseDiagram.Decay.Radial
open FixedCenter.Large.Response (tilt)

/-- A field of strength n^Q on the wall leaves each pair from depth n to the wall
smaller in absolute value than the requested inverse power. -/
def Decay (N : ℕ+) (β h : ℝ) (Q P : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 → ∀ᶠ L : Side in atTop,
    Set.InjOn (project L) (box (r+2) : Set Site) ∧
    ∀ a j : Fin N, a ≠ j → ∀ x ∈ box r, rad x + n ≤ r → ∀ y ∈ Wire.wall r,
      |Wire.pair (ShortArm.Wall.add (tilt β (project L) j h) j
        ((Wire.wall r).image (project L)) ((n:ℝ)^Q)) a (project L x) (project L y)| ≤
          1 / (n:ℝ)^P

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall
