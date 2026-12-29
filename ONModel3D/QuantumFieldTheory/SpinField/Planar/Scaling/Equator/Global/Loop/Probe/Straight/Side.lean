module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Outcome
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Physical
import Mathlib.Tactic.NormNum

/-! The same logarithmic diagonal pays both the geometric sum and every opening offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Inner Window.Pulse Potential
open UniqueCFT.Selection.WingMotion (freeSlope)
open Leakage (physical_logarithmic Logarithmic)
open Potential (opening)

variable {C d : ℝ} {A : ℕ → Finset Sweep.Site}
  {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

variable (h : Tube.Box S A R) (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound A R ω C d)
    (hd : 0 < d) (hQ : CompactShell S)

include h hs hf he hc hw hd hQ

theorem shoulder {z : ℝ} (hz : exp z ≤ 1/2000000)
    (hL : Logarithmic (Radial.mean S ∘ opening z)) :
    Shoulder S (freeSlope S) (opening z) (fun j => debit S (opening z j)) :=
  Total.shoulder hs hf he (h.buffered hc hd hw)
    ((family hs hf he hQ z hz).total hs
      (physical_logarithmic h hs hf he hc hw hd hQ hz hL))
    (Potential.opening_valid hz)

theorem uniform (hL : Logarithmic (Radial.mean S ∘ opening (log (1/2000000)))) :
    ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ β ∈ Ioc (0:ℝ) (1/2000000), ∀ t : ℝ,
      (∫ s in Potential.band k, debit S β (t+s)) ≤ D*(1+|log β|) := by
  have hz : exp (log (1/2000000)) ≤ 1/2000000 := (exp_log (by norm_num)).le
  exact uniform_of_sum hs hf he ((family hs hf he hQ _ hz).total hs
    (physical_logarithmic h hs hf he hc hw hd hQ hz hL))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
