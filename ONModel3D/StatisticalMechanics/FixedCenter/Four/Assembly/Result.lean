module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Result

/-! Four orthogonal planes imply the full fixed-origin free limit at every positive zero-magnetization inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly

open PhaseDiagram

theorem free {N : ℕ+} {β : ℝ} (hN : 8 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨A⟩ := Five.Exchange.costs N (6*β)
  have hp := Pressure.bound hN hβ hz hij
  have h := (local_bound hβ A).transfers hN hβ hp hij
  exact Exchange.free_of_transfer h hN hβ hz hij

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly
end
