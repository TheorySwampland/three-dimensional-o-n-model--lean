module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure.Result

/-! Three transfers into the distinguished tilt suffice for the fixed
center limit with four orthogonal planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange

open PhaseDiagram
open Five.Exchange (Cost)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem free_of_transfer {A : Cost N (6*β)} (h : Transfers β i j A)
    (hN : 8 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j) :
    IsFreeBoundaryState β (isotropicState N β) :=
  (h.comparison hN hβ hij).free hβ hz hij

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange
end
