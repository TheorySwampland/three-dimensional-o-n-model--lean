module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Strong
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm.Result

/-! The periodic transfer estimates the internal arm on the strengthened
graph uniformly over free sign connections. This applies both at a
summable zero-field point and in an arbitrary positive field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open Filter
open ExternalField (Profile)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {a j : Fin N} {β h : ℝ}

theorem strong (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h)
    (hs : h = 0 → β ∉ divergenceSet N) (haj : a ≠ j) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
        Wire.Data β a j h r w J → ∀ x : ↥(box r), rad x.val + n ≤ r →
        LeeYang.mean (Clamp.action β a j n r w J) (Flag.reach β a r x.val) ≤ 1/(n:ℝ)^P :=
  of_reference hβ (Reference.Arm.decay hN hβ hh hs haj (P+1) 200)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
