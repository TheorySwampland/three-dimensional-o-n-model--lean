module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Outcome

/-! # Physical short-arm and angular estimates

One fixed geometric sequence gives a bound for every cut. The
single-shoulder prefix only enters through the finite box comparison.
The estimate for the uncut arm is uniform in the time translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse
open Potential (opening)
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {A : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

theorem physical (h : Tube.Box S A R) (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound A R ω C d)
    (hd : 0 < d) (ha : ∃ B, 0 ≤ B ∧ ∀ r > 0, excess S r (8*r) ≤ B)
    (hl : Potential.Power.Linear (Radial.mean S ∘ opening base)) :
    (∀ z : ℝ, exp z ≤ 1 → Straight.Leakage S (opening z)) ∧
      Absolute (freeSlope S) ∧ Edge.Upper S ∧ Edge.Short S ∧
      ∀ k : ℕ, ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, ∀ u ∈ Ioc (0:ℝ) 1,
        (∫ s in Potential.band k, arm S u (t+s)) ≤ L * u ^ (-1/4:ℝ) := by
  have hbuf := h.buffered hc hd hw
  have hx := Tube.bound hs hbuf (h.separated hd hw)
  have h₀ := Tube.nonneg hs hbuf
  obtain ⟨D,_,hD⟩ := strip_bound hs hx
  have ht (t : ℝ) : Tube.reading S t ∈ Icc 0 D := ⟨h₀ t,hD t⟩
  have hQ := Side.compact h hs hf he hc hw ha
  have hsamp := physical_sample h hs hf he hc hw hd hQ base_open hl
  have hsl := hsamp.budget hs
  have hu := Edge.upper_log hs hf he ht (hsamp.debit hs hf he hQ)
  have htr := Edge.transfer hs ht hu (Edge.lower hs hf h₀ hsl)
  obtain ⟨B,hB,hB'⟩ := ha
  have hseam := Crown.bound h hs.translate hc hw hB hB'
  have hb := Potential.opening_valid (base_open.trans (by norm_num : (1:ℝ)/2000000 ≤ 1/16))
  obtain ⟨_,_,hdiag⟩ := Variation.physical h hs hf he hc hw hb
  exact ⟨fun _ hz => (hsl.sample hz).leakage hs hf hl hdiag hx htr hseam,
    physical_absolute h hs hf he hc hw hd hQ base_open hl,hu,Edge.short hs hf h₀ hsl,
    hsamp.arms hs hf hl hdiag hx htr hseam⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
