module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Risk
import Mathlib.Tactic.Linarith

/-! # Actual probability of a rejected magnetic history

All likelihood tests are averaged under independent fair pairs, conditionally
on pinning the displayed angles. The sampled history has the original law,
including the full tilt from the older magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U J Q : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {v : ℝ} {j : Tag}

theorem bad_le (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1) {b c : ℝ≥0∞}
    (hw : ∀ p x, (∫⁻ y, ENNReal.ofReal
      (excess v (evidence ν X U (J ∪ Q) D A (fill Q ((p,y),x)) - 1)) ∂bits) ≤ b)
    (hm : ∀ p i, (∫⁻ y, ENNReal.ofReal
      (excess v (innovation ν X U J D A (p,y) j i)) ∂bits) ≤ c) :
    law ν X A (bad ν X U J D A j Q v) ≤ 2 * (b + c + c) := by
  let E := bad ν X U J D A j Q v
  let f := E.indicator (1 : Sample → ℝ≥0∞)
  have he : MeasurableSet E := measurableSet_bad ν X D A j hq v
  have hf : Measurable f := measurable_const.indicator he
  have hu : On J D A f := by
    intro p q h₁ h₂ h₃
    have h : p ∈ E ↔ q ∈ E := Iff.of_eq (bad_on ν X hd ha hj hq v p q h₁ h₂ h₃)
    by_cases hp : p ∈ E
    · rw [show f p = 1 from Set.indicator_of_mem hp _,show f q = 1 from Set.indicator_of_mem (h.mp hp) _]
    · exact (Set.indicator_of_notMem hp _).trans (Set.indicator_of_notMem (mt h.mpr hp) _).symm
  have hg : Measurable fun p => f p * ENNReal.ofReal (evidence ν X U J D A p) :=
    hf.mul (measurable_evidence ..).ennreal_ofReal
  rw [← lintegral_indicator_one he,lintegral_evidence X hν hJ hd ha hf hu,
    lintegral_prod _ hg.aemeasurable]
  suffices ∀ p : White.Sample,
      (∫⁻ y, f (p,y) * ENNReal.ofReal (evidence ν X U J D A (p,y)) ∂bits) ≤
        2 * (b + c + c) from (lintegral_mono this).trans (by simp)
  intro p
  apply le_trans _ (mul_le_mul_right (totalExcess_le ν X D A p v j hq (hw p) (hm p)) 2)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => ?_
  by_cases hp : (p,y) ∈ E
  · have ht := ENNReal.ofReal_le_ofReal (evidence_le_excess ν X D A (p,y) j hq hv hv' hp)
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at ht
    simpa only [f,Set.indicator_of_mem hp,Pi.one_apply,one_mul] using ht
  simp only [f,Set.indicator_of_notMem hp,zero_mul,zero_le]

theorem bad_real_le (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ p x, (∫⁻ y, ENNReal.ofReal
      (excess v (evidence ν X U (J ∪ Q) D A (fill Q ((p,y),x)) - 1)) ∂bits) ≤ ENNReal.ofReal b)
    (hm : ∀ p i, (∫⁻ y, ENNReal.ofReal
      (excess v (innovation ν X U J D A (p,y) j i)) ∂bits) ≤ ENNReal.ofReal b) :
    (law ν X A).real (bad ν X U J D A j Q v) ≤ 6 * b := by
  have h := bad_le X hν hJ hd ha hj hq hv hv' hw hm
  have hi := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_add (by finiteness)
    (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal hb] at hi
  unfold Measure.real
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
