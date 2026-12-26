module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Price
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Charge.Result

/-! The four-plane pressure exponent under zero spontaneous magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {a b : Fin N}

theorem bound (hN : 8 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) : Four.PressureBound β a b :=
  of_prices hN hβ hz hab (Charge.input N)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
