module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Doubling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Measured
import Mathlib.Tactic.NormNum

/-! # The angular estimates on the measured two-radius table

The variation and the single-shoulder inequality use the same entropy,
angular sequence and box bounds. No short-arm estimate enters the
comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential (opening)
open Side (debit)

variable {S : Finset Sweep.Site → ℝ} {M C d z : ℝ}
    {A : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    (h : Tube.Box S A R) (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound A R ω C d)
    (hd : 0 < d) (hQ : Side.CompactShell S) (hz : exp z ≤ 1/2000000)

include h hs hf he hc hw hd hQ hz

theorem physical_signed (hL : Potential.Power.Linear (Radial.mean S ∘ opening z)) :
    Signed S (freeSlope S) (opening z) (fun j => debit S (opening z j)) ∧
    Block S (opening z) (fun j => debit S (opening z j)) := by
  have hb := Potential.opening_valid (hz.trans (by norm_num : (1:ℝ)/2000000 ≤ 1/16))
  obtain ⟨hv,hw',_⟩ := Variation.physical h hs hf he hc hw hb
  have hbuf := h.buffered hc hd hw
  exact ⟨signed hs hb (fun _ => Side.debit_nonneg hs hf he _)
      (fun _ => Side.debit_integrable hs _) (Side.comparison hs hf he hbuf hb)
      hv hw' hL (Tube.bound hs hbuf (h.separated hd hw)),
    Side.block hs hf he hQ z hz⟩

theorem physical_sample (hL : Potential.Power.Linear (Radial.mean S ∘ opening z)) :
    Sample S (opening z) := by
  obtain ⟨hu,hb⟩ := physical_signed h hs hf he hc hw hd hQ hz hL
  exact hb.sample hs (Potential.opening_valid hz) (fun _ => Side.debit_nonneg hs hf he _) hu

theorem physical_absolute (hL : Potential.Power.Linear (Radial.mean S ∘ opening z)) :
    Absolute (freeSlope S) := by
  obtain ⟨hu,hb⟩ := physical_signed h hs hf he hc hw hd hQ hz hL
  exact hb.absolute hs (Potential.opening_valid hz) (fun _ => Side.debit_nonneg hs hf he _) hu
    (Radial.ordered hs hf (Radial.unit_force h hs hf he hc hw) (by norm_num))
    (Radial.slope_local hs)

theorem physical_logarithmic (hL : Logarithmic (Radial.mean S ∘ opening z)) :
    ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ j t,
      (∫ s in Potential.band k, slope S (opening z j/2) (t+s)) ≤
        D * (1+log ((j:ℝ)+1)) := by
  have hb := Potential.opening_valid (hz.trans (by norm_num : (1:ℝ)/2000000 ≤ 1/16))
  obtain ⟨hv,hw',_⟩ := Variation.physical h hs hf he hc hw hb
  have hbuf := h.buffered hc hd hw
  refine (physical_sample h hs hf he hc hw hd hQ hz hL.linear).logarithmic hs hb
    (fun j => Side.debit_nonneg hs hf he (opening z j)) ?_ (Side.block hs hf he hQ z hz)
  exact hL.window hs hb (fun _ => Side.debit_integrable hs _)
    (Side.comparison hs hf he hbuf hb) hv hw' (Tube.bound hs hbuf (h.separated hd hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
