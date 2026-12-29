module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Sector
public import UniqueCFT.Entropy.Loop.TorquePhysical
public import UniqueCFT.Entropy.Loop.Corner.Restore

/-! Half-disk decay and the angular panel estimates yield shoulder
balance and the measured sector for every smaller aperture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Half
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

theorem balance (h : Tube.Box S U R) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d) :
    Shoulder.Balance S (1/2) := by
  obtain ⟨D,hk,hh⟩ := half_bound h hs he hc hw
  exact (Shoulder.inner_balance hs he hh hk (panels h hs.site hc hw)).balance hs.site

theorem physical_sector (h : Tube.Box S U R) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)
    {B : ℝ} (hb : B ∈ Ioc 0 (1/2 : ℝ)) :
    Potential.Sector (mean S) (endpoint S) B := by
  have hf := Radial.sector hs (balance h hs he hc hw)
  have hu : Ioc 0 B ⊆ Ioc 0 (1/2 : ℝ) := Ioc_subset_Ioc le_rfl hb.2
  refine ⟨hb.1,fun x y => (hf.monotone x y).mono hu,fun x y => ?_,
    fun b h' => hf.mean b (hu h')⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hf.positive.le).mp
    (hf.integrable x y)).mono_set hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
