module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Gain
public import UniqueCFT.Selection.PotentialSectorTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Smooth the isolated discrepancy on its original time axis.
The sector estimate supplies raw angular integrability at almost
every translated time before comparison with the isolated reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Probe.Straight.Side (debit debit_nonneg debit_measurable debit_le)
open Probe.Straight.Side.Sector (armLength armLength_measurable)

theorem integrated {S : Finset Sweep.Site → ℝ} {M α β t L K : ℝ}
    (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (ha : 0 < α) (hb : 2*β ∈ Ioc (0:ℝ) (1/1000000)) (hL : 0 ≤ L)
    (hn : Weighted α (smallCharge S (2*β)) t)
    (hw : ∀ b ∈ Ioc 0 (2*β/4), Weighted α (shellLog S (armLength 8) (2*β) b) t ∧
      smooth α (shellLog S (armLength 8) (2*β) b) t ≤ b^(1/8:ℝ)*L + b*K) :
    Weighted α (error S β) t ∧ smooth α (error S β) t ≤
      16*β^(1/8:ℝ)*L + β*K + smooth α (smallCharge S (2*β)) t := by
  have hβ : 0 < β := by linarith only [hb.1]
  obtain ⟨hi,hw',hu⟩ := Sector.time ha (by linarith only [hβ] : 0 ≤ 2*β/4)
    (by norm_num : 0 < (1/8:ℝ)) (shellLog_measurable hs (armLength_measurable 8) _)
    (fun b hb' => shellLog_nonneg _ _ _ hb'.1) hw
  have hd : Weighted α (debit S β) t := by
    refine (Integrable.add hw' hn).mono'
      ((measurable_kernel α).mul ((debit_measurable hs β).comp
        (measurable_const.add measurable_id'))).aestronglyMeasurable ?_
    filter_upwards [hi] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg ha v)
      (debit_nonneg hs hf he β (t+v))),Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (debit_le hs he hb _ hv) (timeKernel_nonneg ha v)
  have hl := integral_mono_ae hd (Integrable.add hw' hn) (hi.mono fun v hv =>
    (mul_le_mul_of_nonneg_left (debit_le hs he hb _ hv) (timeKernel_nonneg ha v)).trans_eq
      (mul_add _ _ _))
  rw [integral_add' hw' hn] at hl
  have hd' : debit S β = error S β := by
    funext x
    rw [debit,ite_eq_left hb]
    rfl
  rw [← hd']
  refine ⟨hd,hl.trans (add_le_add (hu.trans (add_le_add ?_ ?_)) le_rfl)⟩
  · rw [show 2/(1/8:ℝ) = 16 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by linarith only [hβ]) (by linarith only [hβ]) (by norm_num))
      (by norm_num)) hL
  rw [show 2*(2*β/4) = β by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
