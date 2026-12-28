module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Rejection

/-! # A single rejection test for Gaussian and magnetic data

Both perturbations are tested before using the next wall. The
comparison uses the same truth pins with all local reports removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (j : Tag) (Q : Finset Site) (v : ℝ)

def variation : ℝ :=
  ∫ x, |nextDensity ν X U J D A p Q x - nextDensity ν X U J ∅ ∅ p Q x| ∂reference 2 Q

def bad : Set Sample :=
  {p | ¬ (variation ν X U J D A p Q ≤ v ∧
    ∀ i, (prediction ν X U J D A p j i - prediction ν X U J ∅ ∅ p j i) ^ 2 ≤ v)}

theorem perturbation (hp : p ∉ bad ν X U J D A j Q v) :
    (∫ x, |nextDensity ν X U J D A p Q x - nextDensity ν X U J ∅ ∅ p Q x| ∂reference 2 Q) ≤ v ∧
    ∀ i, (prediction ν X U J D A p j i - prediction ν X U J ∅ ∅ p j i) ^ 2 ≤ v :=
  not_not.mp hp

theorem measurable_variation : Measurable (fun p => variation ν X U J D A p Q) :=
  ((nextDensity_measurable ν X U J D A Q).sub
    (nextDensity_measurable ν X U J ∅ ∅ Q)).abs.stronglyMeasurable.integral_prod_right'.measurable

theorem measurableSet_bad : MeasurableSet (bad ν X U J D A j Q v) := by
  change MeasurableSet {p | variation ν X U J D A p Q ≤ v ∧
    ∀ i, (prediction ν X U J D A p j i - prediction ν X U J ∅ ∅ p j i) ^ 2 ≤ v}ᶜ
  refine MeasurableSet.compl ?_
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (measurableSet_le (measurable_variation ..) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_le
      (((measurable_prediction ..).sub (measurable_prediction ..)).pow_const _) measurable_const)

variable {U D A j}

theorem next_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On J D A fun p => nextDensity ν X U J D A p Q := by
  intro p q h₁ h₂ h₃
  funext x
  have he : ∀ i ∈ J ∪ Q, (fill Q (p,x)).1.1 i = (fill Q (q,x)).1.1 i := by
    intro i hi
    by_cases ht : i ∈ Q
    · simp [fill,White.fill,fillRegion,ht]
    · simp [fill,White.fill,fillRegion,ht,h₁ i ((mem_union.mp hi).resolve_right ht)]
  exact congrArg₂ (· / ·) (density_on ν X (J ∪ Q) hd ha _ _ he h₂ h₃)
    (density_on ν X J hd ha _ _ h₁ h₂ h₃)

theorem bad_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) : On J D A fun p => p ∈ bad ν X U J D A j Q v := by
  intro p q h₁ h₂ h₃
  have h₄ : ∀ j ∈ (∅ : Finset White.Tag), j.1 ∈ U := by simp
  have h₅ : ∀ j ∈ (∅ : Finset Tag), j.2.1 ⊆ U := by simp
  simp only [bad,Set.mem_ofPred_eq,variation,next_on ν X J Q hd ha p q h₁ h₂ h₃,
    next_on ν X J Q h₄ h₅ p q h₁ (by simp) (by simp),
    prediction_on ν X J hd ha hj _ p q h₁ h₂ h₃,
    prediction_on ν X J h₄ h₅ hj _ p q h₁ (by simp) (by simp)]

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
