module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform unit-window bounds for the physical free slope and flux. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem split_price (hν : IsFreeBoundaryState betaChi ν) {β : ℝ}
    (hb : β ∈ Ioc 0 (1/16:ℝ)) (t : ℝ) :
    π*(∫ s in t..t+1, |freeSlope (entropy ν) β s|) ≤
      (∫ s in t..t+1, |flux (entropy ν) β s|) +
      2*π*(∫ s in t..t+1, |work (entropy ν) β s|) := by
  have hf := (flux_integrable hν hb t (t+1)).abs
  have hw := (price_integrable hν hb t (t+1)).abs
  have hg := (slope_integrable hν β t (t+1)).abs
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hf (hw.const_mul (2*π))]
  refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one)
    (hg.const_mul _) (hf.add (hw.const_mul _)) ?_
  intro s _
  have hi := abs_sub (flux (entropy ν) β s) (2*π * work (entropy ν) β s)
  unfold flux at hi ⊢
  rwa [add_sub_cancel_right, abs_mul, abs_mul, abs_of_pos pi_pos,
    abs_of_pos (by positivity : 0 < 2*π)] at hi

theorem slope_window (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      (∫ s in t..t+1, |freeSlope (entropy ν) β s|) ≤ C*(1+|t|) := by
  obtain ⟨C,hc,h⟩ := linear hν
  obtain ⟨D,hd,hf⟩ := flux_window hν
  refine ⟨(D + 4*π*C)/π, by positivity, fun t β hb => ?_⟩
  rw [div_mul_eq_mul_div]
  refine (le_div_iff₀' pi_pos).mpr ((split_price hν hb t).trans ?_)
  have hw := Bound.work_at hc h hν hb t
  linarith only [hf t β hb, mul_le_mul_of_nonneg_left hw pi_pos.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
