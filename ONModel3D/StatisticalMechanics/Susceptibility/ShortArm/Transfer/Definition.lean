module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition

/-! Bounds on the finite graph with arbitrary free exterior signs.
The radius may vary with the depth of the vertex under consideration. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open Filter ExternalField
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+}

def Pairs (β : ℝ) (a j : Fin N) (h : ℝ) : Prop :=
  ∀ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
    ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r w J → ∀ x : ↥(box r), rad x.val + n ≤ r →
      ∀ y ∈ Wire.face r, Wire.pair (Wire.action β a (box r) w J) a x y ≤ 1/(n:ℝ)^P

def Reach (β : ℝ) (a j : Fin N) (h : ℝ) : Prop :=
  ∀ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
    ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r w J → ∀ x : ↥(box r), rad x.val + n ≤ r →
      LeeYang.mean (Wire.action β a (box r) w J) (Flag.reach β a r x.val) ≤ 1/(n:ℝ)^P

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
