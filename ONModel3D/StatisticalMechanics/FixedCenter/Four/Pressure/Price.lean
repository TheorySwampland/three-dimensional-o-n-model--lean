module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Variance
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Result

/-! Combining the two ranges using the sampled-variance comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {a b : Fin N}

theorem of_prices (hN : 8 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) (hp : Range.Prices N) : Four.PressureBound β a b := by
  refine of_split hN hβ hz hab ?_ (fun c hca hcb => Round.lower hN hβ hab hca.symm hcb.symm)
  intro c hca hcb
  exact Range.upper_of_comparison hN hβ hab hca hcb hp
    (fun d _ hC => Cost.bound (d := d) hab hβ hca hcb hC)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
