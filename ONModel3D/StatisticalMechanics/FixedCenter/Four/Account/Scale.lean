module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Total
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Estimate

/-! Convert the unnormalized variance of the projected square into the
per-site pressure quantity. Both volume and field cancel exactly. -/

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

theorem scale (hv :
    (∫ z, (B.test.target z - ∫ y, B.test.target y ∂B.D.law)^2 ∂B.D.law) ≤
      2 * B.test.fee B.D B.h Site.constant) :
    B.h * level B.β B.a B.b k B.s B.h * spread B.β B.a B.b B.c k B.s B.h ≤
      32 * Site.constant * level B.β B.a B.b k B.s B.h *
        Stage.expense B.hab B.H B.P B.c B.h := by
  rw [B.variance_eq] at hv
  have hh := B.window.hpos
  have hm := B.window.mpos
  have hn : 0 < (Fintype.card T:ℝ) := by positivity
  have hc := hv.trans (mul_le_mul_of_nonneg_left B.fee_le zero_le_two)
  rw [spread]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hn.le)
    (mul_nonneg hh.le hm.le)).trans_eq ?_
  unfold factorCost
  field_simp
  ring

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
