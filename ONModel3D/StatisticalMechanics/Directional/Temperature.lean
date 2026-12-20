module

public import ONModel3D.StatisticalMechanics.Directional.Channel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Result

/-! The noisy direction experiment can be used at the original critical
temperature and throughout the interval below it, ising-ii/random.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem channel_of_le_critical (hN : 2 ≤ N.val) (hb : β ≤ criticalBeta N) :
    Nonempty (Channel N β) := by
  apply exists_channel
  rw [kappa,← mul_div_assoc,← mul_assoc]
  exact PhaseDiagram.Walk.strict_contraction hN hb

theorem critical_channel (hN : 2 ≤ N.val) : Nonempty (Channel N (criticalBeta N)) :=
  channel_of_le_critical hN le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
