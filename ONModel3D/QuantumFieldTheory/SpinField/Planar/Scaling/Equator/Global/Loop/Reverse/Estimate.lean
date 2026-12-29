module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Opening
import Mathlib.Tactic.NormNum

/-! # Both estimates for the measured radial slope

One logarithmic diagonal at the fixed reference angle supplies the
whole family of smaller initial angles. The hard cut uses the exact
sixteenth-root arm. The reverse inequality uses the same free slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Potential (opening)
open Probe.Straight.Leakage (base base_open Logarithmic)
open Variation.Wedge (moment)
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {S : Finset Sweep.Site → ℝ} {M B C d E z : ℝ}
    {A : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem geometric : Potential.Power.Geometric (opening base) (1/2000000) := by
  refine ⟨?_,16,by norm_num,fun k => ?_⟩
  · rw [opening,Window.aperture,Nat.cast_zero,mul_zero,sub_zero,base,exp_log (by norm_num)]
  rw [opening,log_exp,Window.aperture,sub_add_cancel,base]
  exact log_nonpos (by norm_num) (by norm_num)

theorem estimate (h : Tube.Box S A R) (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound A R ω C d)
    (hd : 0 < d) (ha : ∀ r ≥ (1:ℝ), excess S r (8*r) ≤ B)
    (hm : ∀ n : ℕ, moment S (2^(n+1)) - moment S (2^n) ≤ E)
    (hl : Logarithmic (Radial.mean S ∘ opening base)) (hz : exp z ≤ 1/2000000) :
    Potential.Radial.Estimate (Probe.Straight.arm S) (Tube.reading S)
      (freeSlope S) (opening z) (1/16) := by
  have hA := extend hs ha
  obtain ⟨_,hK,hhalf⟩ := Radial.half_bound h hs he hc hw
  obtain ⟨hloss,hrev⟩ := physical h hs hf he hc hw hd hA hl.linear
    (Variation.Wedge.uniform hs hf he hK hhalf ha hm)
  have hQ := Probe.Straight.Side.compact h hs hf he hc hw hA
  have hsec := Radial.physical_sector h hs he hc hw (B := 1/2000000) (by norm_num)
  have hdiag := Variation.Stair.opening hsec (Potential.opening_valid base_open) geometric hl hz
  have hu := Probe.Straight.Side.shoulder h hs hf he hc hw hd hQ hz hdiag
  have hb := Potential.opening_valid (hz.trans (by norm_num : (1:ℝ)/2000000 ≤ 1/16))
  exact Radial.estimate_free h hs hf he hc hw hd (by norm_num) hb hu
    (hloss z (hz.trans (by norm_num))) hrev

theorem plane_estimate (hν : IsFreeBoundaryState betaChi ν) (hr : Prior.Rectangle)
    (ha : ∀ r ≥ (1:ℝ), excess (entropy ν) r (8*r) ≤ B)
    (hm : ∀ n : ℕ, moment (entropy ν) (2^(n+1)) - moment (entropy ν) (2^n) ≤ E)
    (hl : Logarithmic (Radial.mean (entropy ν) ∘ opening base)) (hz : exp z ≤ 1/2000000) :
    Potential.Radial.Estimate (Probe.Straight.arm (entropy ν)) (Tube.reading (entropy ν))
      (freeSlope (entropy ν)) (opening z) (1/16) := by
  obtain ⟨_,_,hc,hd,hw⟩ := hr
  exact estimate (Plane.box hν) (Plane.strip hν) (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) hc hw hd ha hm hl hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
