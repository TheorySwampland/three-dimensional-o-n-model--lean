module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Shrink
import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Neighbor
import Mathlib.Tactic

/-! The degree bound counts all six oriented neighbours with their
multiplicities. It does not require the period map to be injective. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β h : ℝ}

def budget (β : ℝ) := 9 * (6 * β) + 3

theorem budget_pos (hβ : 0 < β) : 0 < budget β := by
  unfold budget
  positivity

theorem data (hβ : 0 < β) (p : Site →+ T) (hh : 0 < h) (hu : h ≤ 1) :
    Data (interaction β p) (fun _ => h) (budget β) := by
  refine ⟨interaction_symm β p, interaction_nonneg hβ.le p, fun _ => hh.le, ?_, budget_pos hβ⟩
  intro i
  simp only [abs_of_nonneg (interaction_nonneg hβ.le p i _), abs_of_pos hh,
    Conditional.interaction_sum, budget]
  linarith only [hu]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
