module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare
import Mathlib.Tactic.Linarith

/-! Weighted comparison of a positive thermal secant with its soft cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Compare

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained Equator.Loop.Time.Retained.Compare
open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Equator.Loop.Time.Solo Equator.Loop.Probe.Straight

variable {α p ε d v C t : ℝ}

theorem soft (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (he : ε ∈ Ioc (0:ℝ) 1)
    (hC : 0 ≤ C) (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2)
    (hv : 0 < v) (hd : 0 < d) (t : ℝ) :
    smooth α (arm (Surface.entropy τ) v) t ≤ smooth α (signal (Surface.entropy τ) (mask C p ε)) t +
      smooth α (Equator.Loop.Probe.Straight.loss (Surface.entropy τ) d v) t + ε/d * smooth α (arm (Surface.entropy τ) v) t := by
  have hs := Surface.strip τ
  have hf := Surface.entropy_reflection τ
  have hy := Drift.Prefix.straight hI τ ha t
  have hw := Drift.Prefix.secant hI τ ha hv t
  have hl := (hard hs ha hv hd hy).1
  have hm := Solo.Signal.weighted hs hf ha hy (mask_measurable C p ε) (mask_abs hC hp.1 he hc)
  have hi := smooth_mono ha ((weighted_diff hw hl).scale (1-ε/d)) hm
    (pointwise hs hf hC hp.1 he hc hv hd)
  rw [smooth_scale,smooth_diff hw hl] at hi
  have hn := mul_nonneg (div_nonneg he.1.le hd.le)
    (smooth_nonneg ha (loss_nonneg hs hd.le hv.le) t)
  linarith only [hi,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Compare
end
