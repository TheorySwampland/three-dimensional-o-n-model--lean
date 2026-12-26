module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Past
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Prediction

/-! Measurability, bounded coefficients, and all causality properties
of the physical test. -/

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

theorem measurable_stop : MeasurableSet (B.stop ω i) :=
  (measurableSet_accept B.hab B.H B.P ω i B.cont).preimage (continuous_lift B.hab).measurable

theorem measurable_reading {f : (Vertex T → Spin N) → ℝ} (hf : Continuous f) :
    Measurable fun z : B.Space => B.observe ω i f (lift B.hab z) :=
  (Record.measurable_adapted_look B.hab B.cont hf (levels_pre B.hab B.H B.P ω i B.cont)).comp
    (continuous_lift B.hab).measurable

theorem measurable_x : Measurable fun z : B.Space => B.x ω i (lift B.hab z) :=
  B.measurable_reading ω i (Variance.continuous_coordinate _ _)

theorem measurable_d : Measurable fun z : B.Space => B.d ω i (lift B.hab z) :=
  B.measurable_reading ω i
    ((Variance.continuous_coordinate _ B.a).mul (Variance.continuous_coordinate _ B.c))

theorem measurable_A : Measurable fun z : B.Space => B.A ω i (lift B.hab z) :=
  B.measurable_reading ω i
    (((Variance.continuous_coordinate _ B.a).pow 2).sub ((Variance.continuous_coordinate _ B.b).pow 2))

theorem tame_center : Tame (B.test.center ω i) :=
  tame_indicator (B.measurable_stop ω i) ((B.measurable_d ω i).div (B.measurable_x ω i))
    zero_le_two fun _ _ _ => B.ratio_bound ω i _

theorem tame_charge : Tame (B.test.charge ω i) := by
  refine ⟨(((B.measurable_x ω i).pow_const 2).div (B.measurable_A ω i)).indicator
      (B.measurable_stop ω i), ?_⟩
  obtain ⟨K, hK⟩ := ((B.observation (stage i)).tame_penalty (B.P.site i) ω).2
  refine ⟨K, fun z _ => ?_⟩
  rw [abs_of_nonneg (B.charge_nonneg ω i z)]
  exact (B.charge_le ω i z).trans ((le_abs_self _).trans (hK _))

theorem valid_test : B.test.Valid where
  plan := B.valid
  measurable := B.measurable_stop
  coefficient := B.tame_center
  bill := B.tame_charge
  unique ω z _ _ h hi hj :=
    accept_unique B.hab B.H B.P ω (lift B.hab z) hi hj (Sum.inr.inj h)
  known := B.knows
  causal i ω ω' := B.causal ω i ω'

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
