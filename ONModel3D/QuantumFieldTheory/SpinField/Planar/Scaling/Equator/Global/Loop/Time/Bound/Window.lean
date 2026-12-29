module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Work and strip estimates on a unit interval in logarithmic time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Bound

theorem at_window {C t s : ℝ} (hC : 0 ≤ C) (hs : s ∈ Icc t (t+1)) :
    C*(1+|s|) ≤ 2*C*(1+|t|) := by
  have hc : |s| ≤ |t|+1 := abs_le.mpr
    ⟨by linarith only [hs.1, neg_abs_le t], by linarith only [hs.2, le_abs_self t]⟩
  rw [mul_comm 2 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hc,abs_nonneg t]) hC

theorem work_at {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ u β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      |Radial.mean (entropy ν) β u u| + |work (entropy ν) β u| ≤ C*(1+|u|))
    (hν : IsFreeBoundaryState betaChi ν) {β : ℝ} (hb : β ∈ Ioc 0 (1/16:ℝ)) (t : ℝ) :
    (∫ s in t..t+1, |work (entropy ν) β s|) ≤ 2*C*(1+|t|) := by
  have hle : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
  have hi := (price_integrable hν hb t (t+1)).abs
  have hm : (∫ s in t..t+1, |work (entropy ν) β s|) ≤
      ∫ _s in t..t+1, 2*C*(1+|t|) := by
    refine intervalIntegral.integral_mono_on hle hi intervalIntegrable_const ?_
    intro s hs
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((h s β hb).trans (at_window hc hs))
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using hm

end Bound

theorem straight_window (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      π * (∫ s in t..t+1, straightLog (entropy ν) s) ≤ A*(1+|t|) := by
  obtain ⟨_,K,_,h⟩ := log_estimate hν
  obtain ⟨C,hc,hd⟩ := disk_linear hν
  have hk := h.constant
  refine ⟨3*C + π*K, by positivity, fun t => ?_⟩
  refine (h.cumulative (le_add_of_nonneg_right zero_le_one)).trans ?_
  have hu := (le_abs_self _).trans ((hd (t+1)).trans (Bound.at_window hc
    (right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one))))
  have hl := (abs_le.mp (hd t)).1
  linarith only [hu,hl,mul_nonneg (mul_nonneg pi_pos.le hk) (abs_nonneg t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
