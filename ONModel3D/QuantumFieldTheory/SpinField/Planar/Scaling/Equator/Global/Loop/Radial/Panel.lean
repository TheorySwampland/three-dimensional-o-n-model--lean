module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Tip.Frame
public import UniqueCFT.Entropy.Loop.TorqueSelect

/-! A single mesh controls the panel price for all lengths and
orientations at a given aperture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Half
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

theorem panels (h : Tube.Box S U R) (hs : SiteBound S M) (hc : 0 ≤ C)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d) : Flux.AllPanels S := by
  intro K hk
  obtain ⟨F,hf⟩ := Panel.exists_meshAt K
  have hm := (abs_nonneg _).trans (hs 0 ∅)
  refine ⟨2 * Tip.price F M C K d, mul_nonneg zero_le_two (Tip.price_nonneg F hm hc K d), ?_⟩
  intro L hl A V E g
  exact Tip.average g (hw.mono fun _ hb => Tip.frame h hs hb hc hk hl hf g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
