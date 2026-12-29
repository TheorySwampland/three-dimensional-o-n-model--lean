module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Right.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The geometric opening is made before removing either vertical
cutoff. The resulting bound on the infinite force is uniform down
to zero separation via the total mass of the reference corner. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right

open MeasureTheory Real Filter Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat
open Reverse.Bootstrap
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

theorem weighted (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ r > (0:ℝ),
      r * total (entropy ν) r ≤ C + ε * future (budget (entropy ν)) r := by
  have hs := Plane.strip hν
  obtain ⟨he,hf,⟨_,hk,hh⟩,_⟩ := Envelope.inputs hν
  obtain ⟨_,hv,hm⟩ := Envelope.budget_info hs he hk hh
  obtain ⟨A,hA,L,_,ha⟩ := force hν (half_pos hε)
  obtain ⟨R,hR⟩ := eventually_atTop.mp ha
  let C := 2*A + 2*|R| * |stripCeiling (entropy ν)/2|
  refine ⟨C,by unfold C; positivity,fun r hr => ?_⟩
  rcases le_total (r/2) R with h|h
  · have ht := (total_le hs hf he hk hh hr).trans (le_abs_self _)
    have hu := mul_le_mul (show r ≤ 2*|R| by linarith only [h,le_abs_self R]) ht
      (total_nonneg hs hf r) (by positivity)
    unfold C
    linarith only [hu,hA,mul_nonneg hε.le (hv r hr)]
  have ht : ∀ᶠ T : ℝ in atTop, Force.F (entropy ν) T T r ≤
      (A + ε/2 * future (budget (entropy ν)) (r/2)) / (r/2) := by
    filter_upwards [eventually_gt_atTop (L*(r/2)),eventually_gt_atTop (0:ℝ)] with T hT hT'
    rw [le_div_iff₀' (half_pos hr)]
    have hq := hR (r/2) h T T hT hT'
    rw [show 2*(r/2) = r by ring] at hq
    exact hq
  have hu := (le_div_iff₀' (half_pos hr)).mp (total_bound hs hf he hk hh hr ht)
  have hi := mul_le_mul_of_nonneg_left (hm (half_pos hr) hr (half_le_self hr.le)) hε.le
  unfold C
  linarith only [hu,hi,mul_nonneg (abs_nonneg R) (abs_nonneg (stripCeiling (entropy ν)/2))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right
