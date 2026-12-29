module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare.Mono
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weighted
import Mathlib.Tactic.Linarith

/-! Compare the actual smoothed secant with a soft angular mask.
Pay the hard discard and charge the relative softening width to the arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Time.Solo Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M α p ε d v C t : ℝ}

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem pointwise (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (hv : 0 < v) (hd : 0 < d) (u : ℝ) :
    (1-ε/d) * (arm S v u - loss S d v u) ≤ signal S (mask C p ε) u := by
  rcases le_total (ε/d) 1 with h|h
  · refine le_trans ?_ (scaled_slope hs hf hC hp he hc hd u)
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (secant_le hs hd.le hv u))
      (sub_nonneg.mpr h)
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (sub_nonneg.mpr (Leakage.loss_le_arm hs hd.le hv u))).trans
      (Profile.nonneg hs (fun θ hθ => (mask_range hC hp he hc θ hθ).1) u)

theorem soft (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (he : ε ∈ Ioc (0:ℝ) 1)
    (hC : 0 ≤ C) (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2)
    (hv : 0 < v) (hd : 0 < d) (t : ℝ) :
    smooth α (arm (entropy ν) v) t ≤ smooth α (signal (entropy ν) (mask C p ε)) t +
      smooth α (loss (entropy ν) d v) t + ε/d * smooth α (arm (entropy ν) v) t := by
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have hy := Prefix.straight hν ha t
  have hw := Prefix.secant hν ha hv t
  have hl := (hard hs ha hv hd hy).1
  have hm := Solo.Signal.weighted hs hf ha hy (mask_measurable C p ε) (mask_abs hC hp.1 he hc)
  have hi := smooth_mono ha ((weighted_diff hw hl).scale (1-ε/d)) hm
    (pointwise hs hf hC hp.1 he hc hv hd)
  rw [smooth_scale,smooth_diff hw hl] at hi
  have hn := mul_nonneg (div_nonneg he.1.le hd.le)
    (smooth_nonneg ha (loss_nonneg hs hd.le hv.le) t)
  linarith only [hi,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare
end
