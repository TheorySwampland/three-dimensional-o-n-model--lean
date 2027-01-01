module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Adjust
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Budget the corrected finite family before the choice of trial volume or stopping height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Finset
open scoped Classical

variable {I E V : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : I → V →L[ℝ] ℝ) (J : V →L[ℝ] E) (U : I → E) (R : I → V)

theorem correction_cost {C : ℝ} (hp : ∀ i, ‖p i‖ ≤ C) (x : V) :
    ‖adjustment p J U x‖ ≤ (‖J‖ + C * ∑ i, ‖U i‖)*‖x‖ := by
  rw [adjustment,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (J.le_opNorm _) ?_)
  rw [mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right ((p i).le_of_opNorm_le (hp i) x)
    (norm_nonneg _)).trans_eq (by ring)

theorem total_cost {C : ℝ} (hp : ∀ i, ‖p i‖ ≤ C) :
    ∑ i, ‖adjusted p J U R i‖ ≤
      (∑ i, ‖U i‖) + (‖J‖ + C * ∑ i, ‖U i‖) * ∑ i, ‖R i‖ := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => (norm_add_le _ _).trans
    (add_le_add le_rfl (correction_cost p J U hp (R i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
