module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Physical
import Mathlib.Tactic.NormNum

/-! A common set of box measurements supplies the angular and
radial identities. All three conclusions use the original pressures,
before any averaging in time or mixing of the apertures. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    (h : Tube.Box S U R) (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)

include h hs hf he hc hw

theorem physical_force :
    Shoulder.Fillet.UnitForce S (1/16) ∧ Shoulder.Balance S (1/16) ∧
      ∃ F, ForceControl (Shoulder.force S) (1/16) F := by
  obtain ⟨D, hd, hh⟩ := Radial.half_bound h hs he hc hw
  have hp := Radial.panels h hs.site hc hw
  have hg := Radial.balance h hs he hc hw
  have hb : (1/16 : ℝ) ∈ Ioc 0 (1/2) := by norm_num
  exact ⟨fun s hr β hβ => unit_force hs hf he hd hh hp s hr β ⟨hβ.1, hβ.2.trans hb.2⟩,
    restrict_balance hs hg hb, control hs he hd hh hp hg⟩

theorem physical {b : ℕ → ℝ} (hb : Potential.Aperture b (1/16)) :
    Potential.Variation (Radial.mean S ∘ b) (freeSlope S ∘ b)
        (fun j t u => Shoulder.payment S (exp t) (exp u) (b j)) ∧
      (∀ j t u, 0 ≤ Shoulder.payment S (exp t) (exp u) (b j)) ∧
      ∀ t, diskLog S t ≤ Radial.mean S (b 0) t t := by
  obtain ⟨hi, hg, _, ht⟩ := physical_force h hs hf he hc hw
  obtain ⟨_, hd, hh⟩ := Radial.half_bound h hs he hc hw
  exact ⟨change hs he hd hh hi hg ht (by norm_num) hb, nonneg hs hg hb, disk hs hg hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
