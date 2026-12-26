module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Valid
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Bound

/-! Apply the one-site harmonic bound at accepted histories. At rejected
histories both sides of the corresponding indicator identity vanish. -/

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

theorem estimate : B.test.Estimate B.D B.h Site.constant where
  field _ := rfl
  pos := B.window.hpos
  nonneg := Site.constant_pos.le
  visit ω i w w' w'' h₁ h₂ hw η hη := by
    let R' := pre B.hab B.H B.P ω i
    have hk : Knows (fun z => R' (lift B.hab z)) (fun z => z ∈ B.stop ω i) := by
      intro z z' he
      apply propext
      exact (B.knows ω i z z' (by rwa [B.past_eq])).1
    have hx (z : B.Space) (hz : z ∈ B.stop ω i) : .inr (B.P.site i) ∉ R' (lift B.hab z) := by
      rw [show R' (lift B.hab z) = B.test.past ω i z from (B.past_eq ω i z).symm]
      exact B.past_stop ω i z hz
    have hv := Site.visit_bound (dyadicProjection k) (B.P.site i) B.hab B.pos.le
      B.window.plane B.window.sle B.window.hpos B.window.upper B.hca B.hcb
      (adapted_pre B.hab B.H B.P ω i) (levels_pre B.hab B.H B.P ω i B.cont)
      (B.measurable_stop ω i) hk hx h₁ h₂
      (fun z hz y hy he => hw z hz y (by rwa [B.past_eq]) he) hη
    refine le_trans (le_of_eq ?_) (hv.trans_eq ?_)
    · apply congrArg abs
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ B.stop ω i
      · simp only [test, Set.indicator_of_mem hz]
        rfl
      · simp only [test, Set.indicator_of_notMem hz]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ B.stop ω i
      · simp only [test, Set.indicator_of_mem hz]
        rfl
      · simp only [test, Set.indicator_of_notMem hz]

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
