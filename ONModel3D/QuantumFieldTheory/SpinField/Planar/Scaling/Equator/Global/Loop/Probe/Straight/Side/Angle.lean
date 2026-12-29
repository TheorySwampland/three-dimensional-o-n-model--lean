module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Shoulder
public import UniqueCFT.Selection.PotentialFillet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The straight hard cut agrees with the retained half-profile of the physical free slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder (soloError sweepError soloError_nonneg)

variable {S : Finset Sweep.Site → ℝ} {M C d a r z t : ℝ}
variable {b : ℕ → ℝ} {B : ℝ}

theorem slope_profile (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (ha : 0 ≤ a) (t : ℝ) :
    slope S a t = ∫ θ in Ioo a (π/2), Inner.fullProfile S (exp t) θ := by
  rw [slope, Inner.fullMean_half hf hs.site (Front.mask_valid ha)]
  have he : Ioo (0:ℝ) (π/2) ∩ Ioi a = Ioo a (π/2) := by
    ext
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [← he, ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  by_cases h : θ ∈ Ioi a <;> simp [Front.mask, h]

def debit (S : Finset Sweep.Site → ℝ) (β t : ℝ) :=
  if 2*β ∈ Ioc (0 : ℝ) (1/1000000) then soloError S (exp t) β else 0

theorem debit_nonneg (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (β t : ℝ) : 0 ≤ debit S β t := by
  unfold debit
  split
  · rename_i h
    exact soloError_nonneg hs hf he (exp_pos _) (by linarith only [h.1])
      (by linarith only [h.2, pi_gt_three])
  exact le_rfl

theorem comparison (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hc : BufferedExterior S C d)
    (hb : Potential.Aperture b B) :
    ∀ᶠ j in atTop, ∀ t, slope S (b j/2) t ≤ freeSlope S (b j) t +
      Tube.reading S t + b j * Tube.reading S t + 4 * debit S (b j) t := by
  filter_upwards [(hb.small.mono_right nhdsWithin_le_nhds).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2000000)] with j hj t
  have hp := (hb.valid j).1
  have ha : 2*b j ∈ Ioc (0:ℝ) (1/1000000) :=
    ⟨by positivity, by linarith only [hj]⟩
  have hx : 0 ≤ pairLog S t := Tube.nonneg hs hc t
  have hl := freeSlope_lower hs hf he (β := b j) ⟨hp, by linarith only [hj]⟩ hx
  rw [sweepError, log_exp, ← slope_profile hs hf (half_pos hp).le] at hl
  rw [debit, ite_eq_left ha]
  change _ ≤ _ + pairLog S t + b j * pairLog S t + _
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
