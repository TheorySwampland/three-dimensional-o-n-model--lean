module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Bound
public import UniqueCFT.Entropy.Loop.ForceWork
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The angular mean lies between the disk term and the endpoint.
One linear window bound on the force pays for both the endpoint
correction and the work at the same two radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

theorem mean {S : Finset Sweep.Site → ℝ} {M C D : ℝ}
    (hs : StripEntropy S M) (hb : Shoulder.Balance S (1/16)) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h₁ : ∀ t : ℝ, |diskLog S t| ≤ C*(1+|t|))
    (h₂ : ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      (exp t + exp t) * Shoulder.force S (exp t) (exp t) β ≤ D*(1+|t|)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      |Radial.mean S β t t| + |Shoulder.payment S (exp t) (exp t) β| ≤ E*(1+|t|) := by
  have hπ := pi_pos
  refine ⟨C + π*D + D,by positivity,fun t β hβ => ?_⟩
  have ht := h₂ t β hβ
  have hw := (Shoulder.payment_bound hs hb (exp_pos t) (exp_pos t) hβ
    (by linarith only [hβ.2,pi_gt_three])).trans ht
  have hl := Variation.disks hs hb hβ t t
  rw [add_self_div_two] at hl
  have hu := (Radial.sector hs hb).lower hβ t t
  rw [Radial.endpoint,loopProfile,add_self_div_two,mul_assoc π] at hu
  have hmean : |Radial.mean S β t t| ≤ C*(1+|t|) + π*(D*(1+|t|)) := by
    obtain ⟨ha,hb'⟩ := abs_le.mp (h₁ t)
    refine abs_le.mpr ⟨?_,hu.trans (add_le_add hb' (mul_le_mul_of_nonneg_left ht hπ.le))⟩
    exact (neg_le_neg (le_add_of_nonneg_right (by positivity))).trans (ha.trans hl)
  rw [add_mul,add_mul,mul_assoc π]
  exact add_le_add hmean hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound
