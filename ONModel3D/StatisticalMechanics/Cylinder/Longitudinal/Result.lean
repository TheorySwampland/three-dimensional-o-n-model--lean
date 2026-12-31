module

public import ONModel3D.StatisticalMechanics.Cylinder.Longitudinal.Scale
import ONModel3D.StatisticalMechanics.Cylinder.Linear.Spectrum
import ONModel3D.StatisticalMechanics.Cylinder.Origin.Selection
import Mathlib.Tactic.Linarith

/-! The longitudinal intensity is controlled by its zero mode for every
integer frequency. No restriction to the fundamental region is needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Longitudinal

open Filter Shape
open Excess (lower upper)

variable {N : ℕ+} {β ρ δ : ℝ} {r : ℕ} [NeZero r]

theorem bound (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ < 1/1000)
    (hi : Rough N β ρ (spontaneousMagnetization N β) r δ)
    (hc : Shape.Connected N β ρ (spontaneousMagnetization N β) r δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      ∀ k : Frequency, |scaledSpectrum N L β ρ (spontaneousMagnetization N β) r t 0 k| ≤
        C / Real.sqrt L.val := by
  obtain ⟨K,hK,h⟩ := susceptibility hm hδ hi hc
    (Origin.positive hN hβ hm hρ r hδ (by linarith))
  have hr := NeZero.pos r
  refine ⟨K / (ρ * r), by positivity, ?_⟩
  filter_upwards [h, Shape.even] with L hs he t ht k
  exact spectrum_le hρ (by linarith : δ ≤ 1/4) hK.le
    (Linear.spectrum_le_zero he hβ.le 0 k) (hs t ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Longitudinal
