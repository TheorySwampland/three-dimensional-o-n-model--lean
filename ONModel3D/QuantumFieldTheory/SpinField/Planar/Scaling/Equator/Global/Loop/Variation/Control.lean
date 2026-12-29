module

public import UniqueCFT.Entropy.Loop.Turn.Gain
public import UniqueCFT.Entropy.Loop.TorqueSelect
public import UniqueCFT.Entropy.Repair.Reverse
import Mathlib.Tactic.NormNum

/-! The rotating panel controls the force at the largest opening.
Reversing the two shoulders chooses the larger physical radius for
this estimate. Monotonicity then covers every positive inner angle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Shoulder UniqueCFT.Entropy.Sweep.Shoulder.Turn

variable {S : Finset Sweep.Site → ℝ} {M B η K : ℝ}

theorem restrict_balance (hs : StripEntropy S M) (hg : Balance S η) (hb : B ∈ Ioc 0 η) :
    Balance S B := by
  have hu : Ioc 0 B ⊆ Ioc 0 η := Ioc_subset_Ioc_right hb.2
  refine ⟨hb.1, hb.2.trans_lt hg.angle, ?_, ?_, ?_⟩
  · exact fun _ _ hx hy _ hβ => hg.integrable_left hs.submod hs.site hx hy (hu hβ) hb
  · exact fun _ _ hx hy _ hβ => hg.integrable_right hs.submod hs.site hx hy hb (hu hβ)
  exact fun _ _ hx hy β hβ γ hγ => hg.same _ _ hx hy β (hu hβ) γ ⟨hγ.1, hγ.2.trans hb.2⟩

theorem control (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hp : Flux.AllPanels S)
    (hg : Balance S (1/2)) : ∃ C, ForceControl (force S) (1/16) C := by
  obtain ⟨δ, hδ, hr⟩ := exists_range
  obtain ⟨D, hD, hd⟩ := hp _ (show 1 ≤ Panel.Chart.aperture 2 by norm_num [Panel.Chart.aperture])
  have hb : (1/16 : ℝ) ∈ Ioc 0 (1/2) := by norm_num
  refine ⟨priceConstant K D δ, (restrict_balance hs hg hb).control hs.submod hs.site
    (priceConstant_nonneg hk hD hδ) ?_⟩
  intro R r hR hr'
  rcases le_total r R with h | h
  · exact one_force_bound (hr R hR) hs he hg hh hk hd hD hr' h
  rw [hg.symmetric hR hr' hb, add_comm R r, add_right_comm (2:ℝ) R r]
  exact one_force_bound (hr r hr') hs he hg hh hk hd hD hR h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
