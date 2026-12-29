module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Reach
public import UniqueCFT.Entropy.Repair.Reverse

/-! Integrating the left reading orders the opposite radius. Balance
then transfers the inequality to the other radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder (Balance force)

variable {S : Finset Sweep.Site → ℝ} {M B β R s t : ℝ}

theorem force_anti_right (hs : StripEntropy S M) (hg : Balance S B) (hβ : β ∈ Ioc 0 B)
    (hR : 0 < R) (hs₀ : 0 < s) (hst : s ≤ t) :
    force S R t β ≤ force S R s β :=
  integral_mono (hg.integrable_left hs.submod hs.site hR (hs₀.trans_le hst) hβ hβ)
    (hg.integrable_left hs.submod hs.site hR hs₀ hβ hβ)
    (left_anti hs.submod hs.site ⟨hβ.1,hβ.2.trans_lt hg.angle⟩ hst R β)

theorem force_anti_left (hs : StripEntropy S M) (hg : Balance S B) (hβ : β ∈ Ioc 0 B)
    (hR : 0 < R) (hs₀ : 0 < s) (hst : s ≤ t) :
    force S t R β ≤ force S s R β := by
  rw [hg.symmetric (hs₀.trans_le hst) hR hβ,hg.symmetric hs₀ hR hβ]
  exact force_anti_right hs hg hβ hR hs₀ hst

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
