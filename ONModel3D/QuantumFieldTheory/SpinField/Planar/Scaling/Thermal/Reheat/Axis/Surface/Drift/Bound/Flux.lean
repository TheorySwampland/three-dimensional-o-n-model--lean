module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Measured

/-! Control the absolute thermal flux on each unit interval by the straight reading and the work. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Equator Equator.Loop Equator.Loop.Time
open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)

namespace Bound

variable {τ : Length.Band}

theorem work_at {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ u β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      |Radial.mean (Surface.entropy τ) β u u| + |work (Surface.entropy τ) β u| ≤ C*(1+|u|))
    (hI : Input) {β : ℝ} (hb : β ∈ Ioc 0 (1/16:ℝ)) (t : ℝ) :
    (∫ s in t..t+1, |work (Surface.entropy τ) β s|) ≤ 2*C*(1+|t|) := by
  have hle : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
  have hi := (price_integrable hI τ hb t (t+1)).abs
  have hm : (∫ s in t..t+1, |work (Surface.entropy τ) β s|) ≤
      ∫ _s in t..t+1, 2*C*(1+|t|) := by
    refine intervalIntegral.integral_mono_on hle hi intervalIntegrable_const ?_
    intro s hs
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((h s β hb).trans (Equator.Loop.Time.Bound.at_window hc hs))
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using hm

end Bound

theorem straight_window (hI : Input) (τ : Length.Band) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      π * (∫ s in t..t+1, straightLog (Surface.entropy τ) s) ≤ A*(1+|t|) := by
  obtain ⟨_,K,_,h⟩ := log_estimate hI τ
  obtain ⟨C,hc,hd⟩ := disk_linear hI τ
  have hk := h.constant
  refine ⟨3*C + π*K, by positivity, fun t => ?_⟩
  refine (h.cumulative (le_add_of_nonneg_right zero_le_one)).trans ?_
  have hu := (le_abs_self _).trans ((hd (t+1)).trans (Equator.Loop.Time.Bound.at_window hc
    (right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one))))
  have hl := (abs_le.mp (hd t)).1
  linarith only [hu,hl,mul_nonneg (mul_nonneg pi_pos.le hk) (abs_nonneg t)]

private theorem excess_flux (hI : Input) (τ : Length.Band) (t : ℝ)
    {β : ℝ} (hb : β ∈ Ioc 0 (1/16:ℝ)) :
    (∫ s in t..t+1, |flux (Surface.entropy τ) β s|) + (∫ s in t..t+1, flux (Surface.entropy τ) β s) ≤
      2*π*(∫ s in t..t+1, straightLog (Surface.entropy τ) s) +
      4*π*(∫ s in t..t+1, |work (Surface.entropy τ) β s|) := by
  have hs := Surface.strip τ
  have he := Surface.Rim.exterior τ
  obtain ⟨_,_,hp⟩ := Drift.Bound.pair_at hI τ
  have hf := flux_integrable hI τ hb t (t+1)
  have hw := (price_integrable hI τ hb t (t+1)).abs
  have hg := hs.integrable_straight t (t+1)
  rw [← intervalIntegral.integral_add hf.abs hf, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hg.const_mul (2*π)) (hw.const_mul (4*π))]
  refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one) (hf.abs.add hf)
    ((hg.const_mul _).add (hw.const_mul _)) ?_
  intro s _
  obtain ⟨_,_,hc,_,hw'⟩ := hI.panel τ
  have hi := Radial.unit_force (Surface.partition τ) hs (Surface.entropy_reflection τ) he hc hw'
  have h := (Radial.slope_le hs (Surface.entropy_reflection τ) hi
    ⟨hb.1,by linarith only [hb.2]⟩ s).trans (sub_le_self _ (hp s).1)
  refine le_sub_iff_add_le.mp (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [mul_nonneg pi_pos.le (hs.straight_nonneg s),
      mul_nonneg pi_pos.le (abs_nonneg (work (Surface.entropy τ) β s))]
  · unfold flux
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le,
      mul_le_mul_of_nonneg_left (le_abs_self (work (Surface.entropy τ) β s)) pi_pos.le]

theorem flux_window (hI : Input) (τ : Length.Band) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      (∫ s in t..t+1, |flux (Surface.entropy τ) β s|) ≤ C*(1+|t|) := by
  obtain ⟨C,hc,h⟩ := linear hI τ
  obtain ⟨A,ha,he⟩ := straight_window hI τ
  refine ⟨2*A + 8*π*C + 3*C, by positivity, fun t β hb => ?_⟩
  have hf := excess_flux hI τ t hb
  rw [← plane hI τ hb] at hf
  have hw := Drift.Bound.work_at hc h hI hb t
  have h₀ := (le_abs_self _).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (h t β hb))
  have h₁ := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans
    ((h (t+1) β hb).trans (Equator.Loop.Time.Bound.at_window hc
      (right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one)))))).1
  linarith only [hf,he t,mul_le_mul_of_nonneg_left hw pi_pos.le,h₀,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
