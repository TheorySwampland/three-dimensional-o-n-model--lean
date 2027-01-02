module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Margin
import Mathlib.Tactic.Positivity

/-! Use the same perturbation radius with a smaller list budget and a larger error tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Initial



variable {D : ℕ} {C F B γ η y r : ℝ}

theorem Margin.budget (h : Margin D F B γ y r)
    (hC : 0 ≤ C) (hc : C ≤ F) (he : γ ≤ η) : Margin D C B η y r := by
  have hr := h.radius
  have hy := zero_le_one.trans h.positive
  have hb := h.bound
  have hm := multiplier_pos
  refine ⟨hC,hb,h.positive,hr,h.later,h.initial,h.exponential,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hc ?_).trans h.slope
    unfold initialRate
    positivity
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity))).trans
    (h.total.trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Initial
end
