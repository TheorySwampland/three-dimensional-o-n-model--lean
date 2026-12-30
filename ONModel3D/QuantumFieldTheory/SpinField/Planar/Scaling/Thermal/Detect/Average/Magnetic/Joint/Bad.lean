module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Controlling the failure event from the history of a thermal report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (j : Tag) (Q : Finset Site) (v : ℝ)

variable (β) in
def variation : ℝ :=
  ∫ x, |nextDensity β ν X U J D A p Q x - nextDensity β ν X U J ∅ ∅ p Q x| ∂reference 2 Q

variable (β) in
def bad : Set Sample :=
  {p | ¬ (variation β ν X U J D A p Q ≤ v ∧
    ∀ i, (prediction β ν X U J D A p j i - prediction β ν X U J ∅ ∅ p j i) ^ 2 ≤ v)}

theorem perturbation (hp : p ∉ bad β ν X U J D A j Q v) :
    (∫ x, |nextDensity β ν X U J D A p Q x - nextDensity β ν X U J ∅ ∅ p Q x| ∂reference 2 Q) ≤ v ∧
    ∀ i, (prediction β ν X U J D A p j i - prediction β ν X U J ∅ ∅ p j i) ^ 2 ≤ v :=
  not_not.mp hp

theorem measurable_variation : Measurable (fun p => variation β ν X U J D A p Q) :=
  ((nextDensity_measurable ν X U J D A Q).sub
    (nextDensity_measurable ν X U J ∅ ∅ Q)).abs.stronglyMeasurable.integral_prod_right'.measurable

theorem measurableSet_bad : MeasurableSet (bad β ν X U J D A j Q v) := by
  change MeasurableSet {p | variation β ν X U J D A p Q ≤ v ∧
    ∀ i, (prediction β ν X U J D A p j i - prediction β ν X U J ∅ ∅ p j i) ^ 2 ≤ v}ᶜ
  refine MeasurableSet.compl ?_
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (measurableSet_le (measurable_variation ..) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_le
      (((measurable_prediction ..).sub (measurable_prediction ..)).pow_const _) measurable_const)

variable {U D A j}

theorem next_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On J D A fun p => nextDensity β ν X U J D A p Q := by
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
    (hj : j.2.1 ⊆ U) : On J D A fun p => p ∈ bad β ν X U J D A j Q v := by
  intro p q h₁ h₂ h₃
  have h₄ : ∀ j ∈ (∅ : Finset White.Tag), j.1 ∈ U := by simp
  have h₅ : ∀ j ∈ (∅ : Finset Tag), j.2.1 ⊆ U := by simp
  simp only [bad,Set.mem_ofPred_eq,variation,next_on ν X J Q hd ha p q h₁ h₂ h₃,
    next_on ν X J Q h₄ h₅ p q h₁ (by simp) (by simp),
    prediction_on ν X J hd ha hj _ p q h₁ h₂ h₃,
    prediction_on ν X J h₄ h₅ hj _ p q h₁ (by simp) (by simp)]

end Joint

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2)

theorem prediction_sub_le :
    |prediction β ν X U J D A p j i - prediction β ν X U J ∅ ∅ p j i| ≤
      |innovation β ν X U J D A p j i| + |ratio β ν X U J D A p - 1| * (1 / 4) := by
  let a := prediction β ν X U J D A p j i
  let b := prediction β ν X U J ∅ ∅ p j i
  let L := ratio β ν X U J D A p
  have h : a - b = (L * a - b) - (L - 1) * a := by ring
  change |a - b| ≤ |L * a - b| + |L - 1| * (1 / 4)
  rw [h]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (prediction_bound ..) (abs_nonneg _)

variable (β) in
def passes (Q : Finset Site) (v : ℝ) : Prop :=
  deviation β ν X U J D A p Q ≤ v / 4 ∧ ∀ i, |innovation β ν X U J D A p j i| ≤ v / 4

variable {U J} {Q : Finset Site} {v : ℝ}

theorem not_bad (hq : Q ⊆ U \ J) (hv : v ≤ 1)
    (h : passes β ν X U J D A p j Q v) :
    p ∉ bad β ν X U J D A j Q v := by
  intro hp
  apply hp
  have hi := h.1
  have hl := (ratio_sub_one_le (β := β) ν X D A p hq).trans hi
  have hv' : 0 ≤ v := by linarith [abs_nonneg (ratio β ν X U J D A p - 1)]
  refine ⟨(variation_le ν X D A p hq (by linarith)).trans (by linarith), fun i => ?_⟩
  have hb := (prediction_sub_le (β := β) ν X U J D A p j i).trans
    (add_le_add (h.2 i) (mul_le_mul_of_nonneg_right hl (by norm_num)))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (show _ ≤ v by linarith) 2).trans
    (by nlinarith)

end Joint

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag}
    {A B : Finset Tag}

theorem history (X : ℝ) (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On J D A f) :
    (∫⁻ p, f p ∂Magnetic.law ν X B) =
      ∫⁻ σ, ENNReal.ofReal (density β ν X U J ∅ ∅ (blank σ)) *
        (∫⁻ y, f (Joint.attach σ y) * ENNReal.ofReal (ratio β ν X U J D A (Joint.attach σ y))
          ∂referenceLaw) ∂White.spins := by
  have hg : Measurable fun p => f p * ENNReal.ofReal (density β ν X U J D A p) :=
    hf.mul (measurable_density ..).ennreal_ofReal
  have hk : Measurable fun t : Channel.Field × Output =>
      f (Joint.attach t.1 t.2) * ENNReal.ofReal (density β ν X U J D A (Joint.attach t.1 t.2)) :=
    hg.comp attach_preserving.measurable
  rw [forget ν X hab hf (fun p q he hb => hu p q
    (fun i _ => by rw [he]) (fun i _ => by rw [he]) hb),
    observed X hν hJ hd ha hf hu,← attach_preserving.lintegral_comp hg,
    lintegral_prod _ hk.aemeasurable]
  apply lintegral_congr
  intro σ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (density_pos ..).le]
  have he : density β ν X U J ∅ ∅ (blank σ) = density β ν X U J ∅ ∅ (Joint.attach σ y) :=
    (density_blank ν X U J (Joint.attach σ y)).symm
  rw [he,ratio,mul_div_cancel₀ _ (density_pos ..).ne']

theorem density_mass (X : ℝ) (hν : ResamplesWindow β U ν) (hJ : J ⊆ U) :
    (∫⁻ σ, ENNReal.ofReal (density β ν X U J ∅ ∅ (blank σ)) ∂White.spins) = 1 := by
  have h := history X hν hJ (D := ∅) (by simp) (A := ∅) (by simp)
    (Subset.refl _) (f := fun _ => 1) measurable_const (fun _ _ _ _ _ => rfl)
  simp only [ratio,div_self (density_pos ..).ne',ENNReal.ofReal_one,lintegral_const,
    measure_univ,mul_one] at h
  exact h.symm

end Joint

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
