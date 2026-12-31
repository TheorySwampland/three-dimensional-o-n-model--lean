module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Slice
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous

/-! Choose a single reference period after the depth and the box.
The restricted arm tests use only internal bonds. The site profile
induced by the exterior is allowed to use the distinguished component. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open Filter
open ExternalField (Profile)
open LeeYang (mean)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {a j : Fin N} {β h : ℝ} {P : ℕ}

theorem restrict (hβ : 0 ≤ β) (hd : Reference.Arm.Decay a j β h (P+1) 200) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ x ∈ box r, rad x + n ≤ r → ∀ Z : ℝ,
      (∀ w : Profile N, Clamp.Data β j h r w (0 : Empty → ↥(box r) → ℝ) →
        Z ≤ (1+1/(n:ℝ)) * mean (Clamp.action β a j n r w (0 : Empty → ↥(box r) → ℝ))
          (Flag.reach β a r x) + 1/(n:ℝ)^(P+1)) → Z ≤ 1/(n:ℝ)^P := by
  unfold Reference.Arm.Decay at hd
  filter_upwards [hd,eventually_ge_atTop 3] with n hn hn' r hr hr'
  obtain ⟨L,hi,hL⟩ := (hn r hr hr').exists
  intro x hx hx' Z hZ
  exact slice hβ hn' a j h hi (Flag.continuous_reach β a r x) (hL x hx hx') hZ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
