module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Outer

/-! Return the table expectations to the spin law. In the center term
the square coefficient is known before reading, so the conditional
magnetization can be evaluated at exactly this stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

namespace Setup
variable (B : Setup N k R m)

variable (ω : Tape (DyadicTorus k) (R+1)) (i : Slot (DyadicTorus k) (R+1))

theorem tame_outer {g : B.Space → ℝ} (hg : Tame g) :
    Variance.Tame (fun σ => g (outer B.a B.b σ)) := by
  obtain ⟨K, hK⟩ := hg.bounded
  exact ⟨hg.measurable.comp (continuous_outer B.a B.b).measurable,
    K, fun σ => hK _ (cube_outer σ)⟩

theorem jump_le :
    (∫ z, B.test.jumpCost ω i z ∂B.D.law) ≤
      mean B.H (Stage.penalty B.hab B.H B.P (stage i) (B.P.site i) ω) := by
  have ht := B.valid_test.tame_jump ω i
  rw [integral_pendantData B.hab B.β (dyadicProjection k) B.s B.h ht.measurable]
  exact Variance.mean_tame_mono B.cont (B.tame_outer ht)
    ((B.observation (stage i)).tame_penalty (B.P.site i) ω) (B.jump_point ω i)

theorem center_eq :
    (∫ z, B.test.meanCost ω B.D i z ∂B.D.law) =
      mean B.H (fun σ => B.test.center ω i (outer B.a B.b σ)^2 * B.x ω i σ) := by
  let g := fun z => B.test.center ω i z ^ 2
  have hg : Tame g := (B.tame_center ω i).pow 2
  have hk : Knows (fun z => pre B.hab B.H B.P ω i (lift B.hab z)) g := by
    intro z z' he
    exact congrArg (· ^ 2) (B.knows ω i z z' (by rwa [B.past_eq])).2
  have he (z : B.Space) :
      B.test.meanCost ω B.D i z = g z * B.D.mag (.inr (B.P.site i)) z := by
    by_cases hz : z ∈ B.stop ω i
    · simp only [Test.meanCost, Test.place, g, test, Set.indicator_of_mem hz]
      rw [mul_comm]
    · simp only [Test.meanCost, g, test, Set.indicator_of_notMem hz,
        zero_pow (by norm_num : 2 ≠ 0), zero_mul]
  simp_rw [he]
  refine (integral_mag B.hab B.β (dyadicProjection k) B.s B.h hg (.inr (B.P.site i))).trans ?_
  have ht := B.tame_outer hg
  obtain ⟨K, hK⟩ := ht.2
  exact (Record.mean_adapted_look B.hab B.cont
    (Variance.continuous_coordinate (Sum.inr (B.P.site i) : Vertex T) B.a)
    (adapted_pre B.hab B.H B.P ω i) (levels_pre B.hab B.H B.P ω i B.cont)
    (Site.knows_outer B.hab (adapted_pre B.hab B.H B.P ω i) hk) ht.1 hK).symm

theorem center_le :
    (∫ z, B.test.meanCost ω B.D i z ∂B.D.law) ≤
      2 * mean B.H (Stage.cross B.hab B.H B.P (stage i) B.c (B.P.site i) ω) := by
  have tx := (Stage.signal_X B.hab B.cont B.P (stage i)).tame (B.P.site i) ω
  have tg := (Stage.signal_Z B.hab B.cont B.P (stage i) B.c).tame (B.P.site i) ω
  have te := Stage.weight_tame (Stage.entry_weight B.hab B.cont B.P (stage i)) (B.P.site i) ω
  have hx : Variance.Tame (B.x ω i) := by rw [show B.x ω i = _ from funext (B.x_eq ω i)]; exact tx
  rw [B.center_eq, ← LayerBridge.Capacity.mean_const_mul]
  exact Variance.mean_tame_mono B.cont
    (Stage.tame_mul (B.tame_outer ((B.tame_center ω i).pow 2)) hx)
    ((Stage.tame_mul te (Stage.tame_mul tx tg)).const_mul 2) (B.center_point ω i)

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
