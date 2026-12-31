module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition

/-! The reference probability only uses bonds internal to the box.
The size of the even period can be chosen after fixing the box. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm

open Filter PhaseDiagram.Threshold PhaseDiagram.Decay.Radial
open FixedCenter.Large.Response (tilt)
open LeeYang (mean)

def Decay {N : ℕ+} (a j : Fin N) (β h : ℝ) (P Q : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 → ∀ᶠ L : Side in atTop,
    Set.InjOn (project L) (box (r+2) : Set Site) ∧
    ∀ x ∈ box r, rad x + n ≤ r →
      mean (ShortArm.Wall.add (tilt β (project L) j h) j
        ((Wire.wall r).image (project L)) ((n:ℝ)^Q))
        (fun σ => Flag.reach β a r x (fun i => σ (project L i.val))) ≤ 1 / (n:ℝ)^P

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm
