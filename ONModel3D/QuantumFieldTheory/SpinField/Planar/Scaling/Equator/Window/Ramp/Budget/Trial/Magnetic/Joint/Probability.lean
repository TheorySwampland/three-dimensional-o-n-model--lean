module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.History
import Mathlib.Tactic.Linarith

/-! # Probability of a rejected joint record in the original experiment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

variable {ν : Channel.State} {U J Q : Finset Site} {D : Finset White.Tag}
    {A B : Finset Tag} {v : ℝ} {j : Tag}

def smallWall (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (v : ℝ) (b : ℝ≥0∞) : Prop :=
  ∀ σ, (∫⁻ y, ENNReal.ofReal (excess v
    (centeredValue (state ν X U J ∅ ∅ (blank σ)) X D A y (fun _ => 1))) ∂referenceLaw) ≤ b

def smallTrial (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (j : Tag) (v : ℝ) (b : ℝ≥0∞) : Prop :=
  ∀ σ i, (∫⁻ y, ENNReal.ofReal (excess v
    (centeredValue (state ν X U J ∅ ∅ (blank σ)) X D A y (Signs.Tail.clipped j i)))
      ∂referenceLaw) ≤ b

theorem conditional_bound (ν : Channel.State) (X : ℝ) (σ : Channel.Field)
    (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1) {b c : ℝ≥0∞}
    (hw : smallWall ν X U (J ∪ Q) D A v b) (hm : smallTrial ν X U J D A j v c) :
    (∫⁻ y, (bad ν X U J D A j Q v).indicator (1 : Sample → ℝ≥0∞) (attach σ y) *
      ENNReal.ofReal (ratio ν X U J D A (attach σ y)) ∂referenceLaw) ≤ 2 * (b + c + c) := by
  have h : (∫⁻ y, ENNReal.ofReal (totalExcess ν X U J D A (attach σ y) Q v j)
      ∂referenceLaw) ≤ b + c + c := by
    apply totalExcess_le ν X D A σ v j
    · intro x
      apply le_trans _ (hw (fillRegion Q σ x))
      refine lintegral_mono fun y => le_of_eq ?_
      exact congrArg (fun r => ENNReal.ofReal (excess v r))
        (centered_one ν X U (J ∪ Q) D A (fill Q (attach σ y,x))).symm
    · intro i
      apply le_trans _ (hm σ i)
      refine lintegral_mono fun y => le_of_eq ?_
      exact congrArg (fun r => ENNReal.ofReal (excess v r))
        (centered_trial ν X U J D A (attach σ y) j i).symm
  apply le_trans _ (mul_le_mul_right h 2)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => ?_
  by_cases hp : attach σ y ∈ bad ν X U J D A j Q v
  · have ht := ENNReal.ofReal_le_ofReal (ratio_le_excess ν X D A (attach σ y) j hq hv hv' hp)
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at ht
    simpa only [Set.indicator_of_mem hp,Pi.one_apply,one_mul] using ht
  simp only [Set.indicator_of_notMem hp,zero_mul,zero_le]

theorem bad_real_le (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B)
    (hj : j.2.1 ⊆ U) (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hw : smallWall ν X U (J ∪ Q) D A v (ENNReal.ofReal b))
    (hm : smallTrial ν X U J D A j v (ENNReal.ofReal b)) :
    (law ν X B).real (bad ν X U J D A j Q v) ≤ 6 * b := by
  let E := bad ν X U J D A j Q v
  let f := E.indicator (1 : Sample → ℝ≥0∞)
  have he : MeasurableSet E := measurableSet_bad ν X U J D A j Q v
  have hf : Measurable f := measurable_const.indicator he
  have hu : On J D A f := by
    intro p q h₁ h₂ h₃
    have h : p ∈ E ↔ q ∈ E := Iff.of_eq (bad_on ν X J Q v hd ha hj p q h₁ h₂ h₃)
    by_cases hp : p ∈ E
    · rw [show f p = 1 from Set.indicator_of_mem hp _,show f q = 1 from Set.indicator_of_mem (h.mp hp) _]
    · exact (Set.indicator_of_notMem hp _).trans (Set.indicator_of_notMem (mt h.mpr hp) _).symm
  have h : law ν X B E ≤ 2 * (ENNReal.ofReal b + ENNReal.ofReal b + ENNReal.ofReal b) := by
    rw [← lintegral_indicator_one he,history X hν hJ hd ha hab hf hu]
    apply (lintegral_mono (fun σ => mul_le_mul_right (conditional_bound ν X σ hq hv hv' hw hm)
      (ENNReal.ofReal (density ν X U J ∅ ∅ (blank σ))))).trans
    rw [lintegral_mul_const' _ _ (by finiteness),density_mass X hν hJ,one_mul]
  have hi := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_add (by finiteness)
    (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal hb] at hi
  change (law ν X B E).toReal ≤ _
  linarith

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
