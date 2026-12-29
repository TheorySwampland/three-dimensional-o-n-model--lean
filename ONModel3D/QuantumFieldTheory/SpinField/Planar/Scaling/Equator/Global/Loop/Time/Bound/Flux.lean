module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Measured
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control the absolute flux by its positive part and the change of the mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem excess_flux (hν : IsFreeBoundaryState betaChi ν) (t : ℝ)
    {β : ℝ} (hb : β ∈ Ioc 0 (1/16:ℝ)) :
    (∫ s in t..t+1, |flux (entropy ν) β s|) + (∫ s in t..t+1, flux (entropy ν) β s) ≤
      2*π*(∫ s in t..t+1, straightLog (entropy ν) s) +
      4*π*(∫ s in t..t+1, |work (entropy ν) β s|) := by
  have hs := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,_,hp⟩ := Bound.pair hν
  have hf := flux_integrable hν hb t (t+1)
  have hw := (price_integrable hν hb t (t+1)).abs
  have hg := hs.integrable_straight t (t+1)
  rw [← intervalIntegral.integral_add hf.abs hf, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hg.const_mul (2*π)) (hw.const_mul (4*π))]
  refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one) (hf.abs.add hf)
    ((hg.const_mul _).add (hw.const_mul _)) ?_
  intro s _
  obtain ⟨_,_,hc,_,hw'⟩ := Prior.rectangle
  have hi := Radial.unit_force (Plane.box hν) hs (Plane.reflection hν) he hc hw'
  have h := (Radial.slope_le hs (Plane.reflection hν) hi
    ⟨hb.1,by linarith only [hb.2]⟩ s).trans (sub_le_self _ (hp s).1)
  refine le_sub_iff_add_le.mp (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [mul_nonneg pi_pos.le (hs.straight_nonneg s),
      mul_nonneg pi_pos.le (abs_nonneg (work (entropy ν) β s))]
  · unfold flux
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le,
      mul_le_mul_of_nonneg_left (le_abs_self (work (entropy ν) β s)) pi_pos.le]

theorem flux_window (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      (∫ s in t..t+1, |flux (entropy ν) β s|) ≤ C*(1+|t|) := by
  obtain ⟨C,hc,h⟩ := linear hν
  obtain ⟨A,ha,he⟩ := straight_window hν
  refine ⟨2*A + 8*π*C + 3*C, by positivity, fun t β hb => ?_⟩
  have hf := excess_flux hν t hb
  rw [← plane hν hb] at hf
  have hw := Bound.work_at hc h hν hb t
  have h₀ := (le_abs_self _).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (h t β hb))
  have h₁ := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans
    ((h (t+1) β hb).trans (Bound.at_window hc
      (right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one)))))).1
  linarith only [hf,he t,mul_le_mul_of_nonneg_left hw pi_pos.le,h₀,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
