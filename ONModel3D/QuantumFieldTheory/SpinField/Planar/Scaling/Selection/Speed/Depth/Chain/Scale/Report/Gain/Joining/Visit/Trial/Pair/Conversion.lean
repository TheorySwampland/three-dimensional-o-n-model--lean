module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Choose the probability exponent with the strong installed width after the weak spherical width and both scalar complexity prices are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Pairing

open Network Network.Flow
open Real (log)

variable {κ ι : Type} {μ η : Wide} {c d : ℝ}

theorem positive_cost_rate (F : Frame κ) (hc : 0 < c) : 0 < rate F c := by
  have h : markPrice F.ratio.val ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (inv_pos.mpr F.ratio.property).le _)
      (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (pow_le_one₀ (inv_pos.mpr F.ratio.property).le (inv_le_one_of_one_le₀ F.ratio_ge))
  exact sub_pos.mpr ((Real.log_nonpos (markPrice_pos F.ratio.property).le h).trans_lt hc)

theorem exponent_under (F : Frame κ) (G : Frame ι) (hb : 0 < μ.val)
    (he : 0 < η.val) (hc : 0 < c) (hd : 0 < d) :
    ∃ c' ≥ c, exponent F μ c' ≤ exponent G η d := by
  let u := Real.log (markPrice F.ratio.val)
  let r := μ.val * rate G d / η.val
  let c' := max c (r + u)
  have h₁ : c ≤ c' := le_max_left ..
  have h₂ : r ≤ rate F c' := le_sub_iff_add_le.mpr (le_max_right ..)
  have h₃ : μ.val * rate G d ≤ rate F c' * η.val := (div_le_iff₀ he).mp h₂
  refine ⟨c',h₁,(div_le_div_iff₀ (add_pos hb (positive_cost_rate F (hc.trans_le h₁)))
    (add_pos he (positive_cost_rate G hd))).mpr ?_⟩
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Pairing
end
