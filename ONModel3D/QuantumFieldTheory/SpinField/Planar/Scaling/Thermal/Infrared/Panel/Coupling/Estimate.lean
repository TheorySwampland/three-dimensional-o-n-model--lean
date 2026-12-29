module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! The posterior from one approximate dual optimizer works at once
against every bounded test on the other record. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling

open MeasureTheory Finset
open Scaling.Equator.Window.Ramp.Dual

variable {ι Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {R : Agreement ι Ω} {P : Measure Ω} {A B : Finset ι}


variable {Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [DecidableEq ι] {C : Finset ι} {F : Ω → ℝ} {d : ℝ}

theorem predict (w : Refresh R P B X) (hp : Bounded R P Q)
    (ha : A ⊆ C) (hi : Disjoint C B) (hd : 0 < d)
    (hg : cost R P Q (C ∪ B) + cost R P Q A - cost R P Q C - cost R P Q (A ∪ B) ≤ d^4/8)
    (hf : Stress.Fixed.Gap.Report.Test F 1) (hF : Uses R B F) :
    ∃ q : Ω → ℝ, Stress.Fixed.Gap.Report.Test q 1 ∧ Uses R A q ∧ ∀ Z : Ω → ℝ,
      Stress.Fixed.Gap.Report.Test Z 1 → Uses R C Z →
      |(∫ x, Z x * F x ∂Q) - ∫ x, Z x * q x ∂Q| ≤ d := by
  by_cases hs : 1 ≤ d
  · refine ⟨fun _ => 0,⟨measurable_const,by simp⟩,fun _ _ _ => rfl,fun Z hz _ => ?_⟩
    simp only [mul_zero,integral_zero,sub_zero]
    exact ((hz.mul hf).mean Q).trans (by rwa [one_mul])
  have hd' := lt_of_not_ge hs
  obtain ⟨_,hmem,hu⟩ := exists_lt_of_lt_csSup (values_nonempty R P Q (A ∪ B))
    (show cost R P Q (A ∪ B) - d^2/16 < cost R P Q (A ∪ B) from
      sub_lt_self _ (by positivity))
  obtain ⟨u,hU,rfl⟩ := hmem
  refine ⟨w.predict u F,⟨w.measurable_predict _ hf.1,w.predict_bound _ hf.1 hf.2⟩,
    w.prediction_uses hU hF,fun Z hz hZ => ?_⟩
  have he (t : ℝ) := w.deviation (t := t) hp hU hF hZ ha hi hf.1 hf.2 hz.1 hz.2
  have h₁ := he (t := d/4) (by rw [abs_of_pos (by positivity)]; linarith)
  have h₂ := he (t := -(d/4)) (by rw [abs_neg,abs_of_pos (by positivity)]; linarith)
  have hc : d^4 ≤ d^2 := pow_le_pow_of_le_one hd.le hd'.le (by decide : 2 ≤ 4)
  generalize (∫ x, Z x * F x ∂Q) - (∫ x, Z x * w.predict u F x ∂Q) = r at h₁ h₂ ⊢
  apply abs_le.mpr
  have hj : cost R P Q (C ∪ B) + cost R P Q A - cost R P Q C - cost R P Q (A ∪ B) ≤ d^2/8 :=
    hg.trans (div_le_div_of_nonneg_right hc (by norm_num))
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linear_combination 4 * h₂ + 4 * hu.le + 4 * hj
  apply le_of_mul_le_mul_left _ hd
  linear_combination 4 * h₁ + 4 * hu.le + 4 * hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
end
