module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair.Center
import Mathlib.Tactic.Linarith

/-! A centred test eliminates every trial prediction on the conditioning record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair

open MeasureTheory Filter
open Stress.Fixed.Gap.Report (Test)

variable {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F Z : Ω → ℝ}

theorem residual (hm : m ≤ m₀) (hf : Test F 1) (hz : Test Z 1)
    {q : Ω → ℝ} (hq : Test q 1) (hqm : Measurable[m] q)
    (he : ∀ g : Ω → ℝ, Test g 1 → Measurable[m] g →
      (∫ x, g x * F x ∂Q) = ∫ x, g x * q x ∂Q) :
    ∃ g : Ω → ℝ, Test g 1 ∧ Measurable[m] g ∧
      ∀ v : Ω → ℝ, Test v 1 → Measurable[m] v →
        (∫ x, (Z x - g x)/2 * F x ∂Q) - (∫ x, (Z x - g x)/2 * v x ∂Q) =
        ((∫ x, Z x * F x ∂Q) - (∫ x, Z x * q x ∂Q))/2 := by
  obtain ⟨g,hg,hu,ho⟩ := center (Q := Q) hm hz
  refine ⟨g,hg,hu,fun v hv hm' => ?_⟩
  have expand (u : Ω → ℝ) (hi : Test u 1) :
      (∫ x, (Z x - g x)/2 * u x ∂Q) =
        ((∫ x, Z x * u x ∂Q) - ∫ x, g x * u x ∂Q)/2 := by
    simp only [div_mul_eq_mul_div,sub_mul]
    rw [integral_div, integral_sub ((hz.mul hi).integrable Q) ((hg.mul hi).integrable Q)]
  have orth (u : Ω → ℝ) (hi : Test u 1) (hs : Measurable[m] u) :
      (∫ x, Z x * u x ∂Q) = ∫ x, g x * u x ∂Q := by
    simpa only [mul_comm] using ho u hi hs
  rw [expand F hf,expand v hv,orth v hv hm',he g hg hu]
  rw [orth q hq hqm]
  ring

theorem half_test (hz : Test Z 1) {g : Ω → ℝ} (hg : Test g 1) :
    Test (fun x => (Z x-g x)/2) 1 := by
  refine ⟨(hz.1.sub hg.1).div_const _,fun x => ?_⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (Z x) (g x),hz.2 x,hg.2 x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair
