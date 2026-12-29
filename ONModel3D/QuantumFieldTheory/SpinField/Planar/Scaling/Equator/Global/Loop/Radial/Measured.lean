module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Strip

/-! Both signed estimates and the angular order hold for the measured
free slope. The fixed frame budget supplies the strip bound at late
times and the unit force used to compare different angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Shoulder UniqueCFT.Selection.WingMotion
open Probe Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

variable {B C d : ℝ} {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ}
    {A : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    (h : Tube.Box S A R) (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound A R ω C d)

include h hs hf he hc hw

theorem unit_force : Fillet.UnitForce S (1/2) := by
  obtain ⟨_,hd,hh⟩ := half_bound h hs he hc hw
  exact Variation.unit_force hs hf he hd hh (panels h hs.site hc hw)

theorem estimate_free (hd : 0 < d) (hB : B ≤ 1/2)
    (hb : Potential.Aperture b B) (hu : Straight.Shoulder S (freeSlope S) b U)
    (hl : Leakage S b) (hp : Reverse S) :
    Potential.Radial.Estimate (arm S) (Tube.reading S) (freeSlope S) b B := by
  have hx := Tube.bound hs (h.buffered hc hd hw) (h.separated hd hw)
  exact (expense hs hb hu hl hx).estimate hs hb
    (ordered hs hf (unit_force h hs hf he hc hw) hB) (fun _ _ => slope_local hs _) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
