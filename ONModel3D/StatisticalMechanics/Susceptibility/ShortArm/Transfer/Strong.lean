module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Restriction
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Removal
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Result

/-! First transfer the probability of reaching the wall. The arm
depends only on internal bond marks, so a comparison with every
exterior profile on a genuine periodic box suffices. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open Filter ExternalField
open PhaseDiagram.Decay.Radial (rad)
open LeeYang (mean)

variable {N : ℕ+} {a j : Fin N} {β h : ℝ}

theorem of_reference (hβ : 0 < β) {P : ℕ}
    (ht : Reference.Arm.Decay a j β h (P+1) 200) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
        Wire.Data β a j h r w J → ∀ x : ↥(box r), rad x.val + n ≤ r →
        mean (Clamp.action β a j n r w J) (Flag.reach β a r x.val) ≤ 1/(n:ℝ)^P := by
  filter_upwards [restrict hβ.le ht,Clamp.compare hβ j h (P+1)] with n hn hc r hr hr' K _ w J hw x hx
  refine hn r hr hr' x.val x.property hx _ fun w' hw' => ?_
  exact hc r hr hr' K Empty a a w w' J 0 hw.clamp hw' _
    (Flag.continuous_reach β a r x.val) fun σ =>
      ⟨Flag.reach_nonneg hβ.le a _ _ σ,Flag.reach_le_one hβ.le a _ _ σ⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
