module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Report
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Increasing the width and the scalar complexity price together preserves the probability exponent exactly. This permits the original positive-width kernel in a comparison at the empty domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Pairing

open Network Network.Flow
open Real (log)
variable {κ : Type} {μ a θ : Wide} {c : ℝ}

theorem raised_exponent (F : Frame κ) (hμ : 0 < μ.val)
    (hr : log (markPrice F.ratio.val) < c) (ha : μ.val < a.val) :
    ∃ c' > c, exponent F a c' = exponent F μ c := by
  let r := a.val / μ.val
  have hr₁ : 1 < r := (one_lt_div hμ).mpr ha
  have hr₀ := zero_lt_one.trans hr₁
  have he : r*μ.val = a.val := div_mul_cancel₀ _ hμ.ne'
  have hp : 0 < rate F c := sub_pos.mpr hr
  let c' := c + (r-1)*rate F c
  have h₁ : c < c' := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hr₁) hp)
  have h₂ : rate F c' = r * rate F c := by
    unfold c' rate
    ring
  refine ⟨c',h₁,?_⟩
  rw [exponent,exponent,h₂,← he,← mul_add,mul_div_mul_left _ _ hr₀.ne']

theorem midpoint_exponent (F : Frame κ) (hμ : 0 < μ.val) (hc : 0 < c) (hθ : μ.val < θ.val) :
    ∃ a : Wide, μ.val < a.val ∧ a.val < θ.val ∧
      ∃ c' > c, exponent F a c' = exponent F μ c := by
  have hm : markPrice F.ratio.val ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (inv_pos.mpr F.ratio.property).le _)
      (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (pow_le_one₀ (inv_pos.mpr F.ratio.property).le (inv_le_one_of_one_le₀ F.ratio_ge))
  have hr := (Real.log_nonpos (markPrice_pos F.ratio.property).le hm).trans_lt hc
  obtain ⟨x,hx,hx'⟩ := exists_between hθ
  let a : Wide := ⟨x,μ.nonneg.trans hx.le,hx'.le.trans θ.le_one⟩
  exact ⟨a,hx,hx',raised_exponent F hμ hr (a:=a) hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Pairing
end
