module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Sector.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weighted
import Mathlib.Tactic.Linarith

/-! Time control of the two physical charges follows from the common
angular profile and the exact normalization on the smaller aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Probe.Straight.Side.Sector (farLog)

variable {S : Finset Sweep.Site → ℝ} {M α β t : ℝ}

private theorem scale {Y Z : ℝ → ℝ} {c : ℝ} (hy : Weighted α Y t)
    (he : ∀ s, Z s = c * Y s) : Weighted α Z t := by
  unfold Weighted at *
  simpa only [he,mul_left_comm _ c] using hy.const_mul c

theorem profiles (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (ha : 0 < α)
    (hb : 2*β ∈ Ioc (0:ℝ) (1/1000000)) (hw : Weighted α (straightLog S) t) :
    Weighted α (farLog S (1/128) (2*β)) t ∧ Weighted α (smallCharge S (2*β)) t ∧
    0 ≤ smooth α (signal S (far β)) t ∧ 0 ≤ smooth α (signal S (near β)) t := by
  have hu : β ∈ Ioc (0:ℝ) 1 :=
    ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  exact ⟨scale (Signal.weighted_far hs hf ha hw hu) (far_eq S hb),
    scale (Signal.weighted_near hs hf ha hw hu) (near_eq S hb),
    smooth_nonneg ha (Signal.nonneg_far hs hu) t,
    smooth_nonneg ha (Signal.nonneg_near hs hu) t⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
