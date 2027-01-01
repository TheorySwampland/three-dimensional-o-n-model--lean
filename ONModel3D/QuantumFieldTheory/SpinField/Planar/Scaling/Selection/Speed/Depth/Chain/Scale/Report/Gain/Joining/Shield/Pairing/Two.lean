module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Variation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The two real estimates can involve different representatives.
Only the low-complexity estimate requires a bounded observable. The
other estimate may come directly from total variation on the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open MeasureTheory Network Network.Flow Network.Diagram
open UniqueCFT.Report (Law splice)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η : Wide} {c y δ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {μ : Measure Ω} {Q : Ω → I → Law Z} {g : (I → Z) → ℝ}
    {q : Law (I → Z)} {l : ℕ} {w : Flow.Family}

def Small (F : Frame κ) (η : Wide) (c : ℝ)
    (μ : Measure Ω) (Q : Ω → I → Law Z) (g : (I → Z) → ℝ)
    (l : ℕ) (w : Flow.Family) (y : ℝ) :=
  ∃ (J : Finset I) (z : I → Z) (H : Ω → ℝ), J.card ≤ l ∧
    y = (∫ ω, (Law.array (Q ω)).mean (fun x => g (splice J z x)) * H ω ∂μ) ∧
    ∀ ω, |H ω| ≤ Slot.price F η.val w * exp (rate F c * complexity w)

structure Two (F : Frame κ) (η : Wide) (c : ℝ)
    (μ : Measure Ω) (Q : Ω → I → Law Z) (g : (I → Z) → ℝ)
    (l : ℕ) (w : Flow.Family) (y : ℝ) : Prop where
  high : |y| ≤ Slot.price F η.val w * exp (-(η.val * complexity w))
  low : Small F η c μ Q g l w y

theorem Two.bound [IsProbabilityMeasure μ] (h : Two F η c μ Q g l w y)
    (hq : Base μ Q q δ) (hf : ∀ x, g x ∈ Set.Icc 0 1) (ha : 0 < η.val) (hc : 0 < c) :
    |y| ≤ (2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^l) * Slot.price F η.val w := by
  obtain ⟨J,z,H,hj,he,hl⟩ := h.low
  have hm : markPrice F.ratio.val ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (inv_pos.mpr F.ratio.property).le _)
      (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (pow_le_one₀ (inv_pos.mpr F.ratio.property).le (inv_le_one_of_one_le₀ F.ratio_ge))
  have hb : 0 < rate F c :=
    sub_pos.mpr ((Real.log_nonpos (markPrice_pos F.ratio.property).le hm).trans_lt hc)
  by_cases hp : 0 < q.mean g
  · obtain ⟨M,_,hM⟩ := cut_price ha hb hp (q.mean_le fun x => (hf x).2)
    have hh := hq.atom hf J z hj H (x := y) (by simpa only [smul_eq_mul] using he)
      ha hb (Slot.price_pos F η.val w).le (u := complexity w)
      (by rw [Real.norm_eq_abs]; exact h.high) (fun ω => by rw [Real.norm_eq_abs]; exact hl ω) M
    rwa [Real.norm_eq_abs,hM,← mul_assoc] at hh
  have hh : y = 0 := by
    rw [he,zero_test hf hp]
    simp only [Law.mean_const,zero_mul,integral_zero]
  rw [hh,abs_zero]
  have hδ := hq.positive
  have := q.mean_nonneg (fun i => (hf i).1)
  exact mul_nonneg (by positivity) (Slot.price_pos ..).le

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
