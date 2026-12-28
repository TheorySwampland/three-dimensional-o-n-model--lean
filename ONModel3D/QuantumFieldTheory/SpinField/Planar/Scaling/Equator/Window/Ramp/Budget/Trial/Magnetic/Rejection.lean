module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tilt

/-! # The rejection event uses only the recorded wall and old reports -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (J : Finset Site) {U Q : Finset Site}
    {D : Finset White.Tag} {A : Finset Tag} {j : Tag}

theorem prediction_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) (i : Fin 2) :
    On J D A fun p => prediction ν X U J D A p j i := by
  intro p q h₁ h₂ h₃
  have hc : Continuous (fun σ => Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i) :=
    (Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2)
  simp only [prediction]
  rw [state_average ν X U J D A p hc.measurable,
    state_average ν X U J D A q hc.measurable,density_on ν X J hd ha p q h₁ h₂ h₃]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun η => ?_))
  have he : ∀ i ∈ U, (fill (U \ J) (p,η)).1.1 i = (fill (U \ J) (q,η)).1.1 i := by
    intro i hi
    by_cases ht : i ∈ J
    · simp [fill,White.fill,fillRegion,ht,h₁ i ht]
    · simp [fill,White.fill,fillRegion,hi,ht]
  have ht : Relay.reading j.2.1 j.2.2 (fillRegion (U \ J) p.1.1 η) =
      Relay.reading j.2.1 j.2.2 (fillRegion (U \ J) q.1.1 η) :=
    Relay.reading_congr (fun i hi => he i (hj hi)) _
  dsimp only
  rw [weight_on ν X hd ha _ _ he h₂ h₃,ht]

theorem innovation_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) (i : Fin 2) :
    On J D A fun p => innovation ν X U J D A p j i := by
  intro p q h₁ h₂ h₃
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (evidence_on ν X J hd ha p q h₁ h₂ h₃)
    (prediction_on ν X J hd ha hj i _ _ h₁ h₂ h₃))
    (prediction_on ν X J hd (A := ∅) (by simp) hj i _ _ h₁ h₂ (by simp))

variable {J}

theorem deviation_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hq : Q ⊆ U \ J) : On J D A fun p => deviation ν X U J D A p Q := by
  intro p q h₁ h₂ h₃
  simp only [deviation,integral_reading_density ν X D ∅ _ hq]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : ∀ i ∈ J ∪ Q, (fill Q (p,x)).1.1 i = (fill Q (q,x)).1.1 i := by
    intro i hi
    by_cases ht : i ∈ Q
    · simp [fill,White.fill,fillRegion,ht]
    · simp [fill,White.fill,fillRegion,ht,h₁ i ((mem_union.mp hi).resolve_right ht)]
  simp only [nextDensity,evidence_on ν X (J ∪ Q) hd ha _ _ he h₂ h₃,
    density_on ν X (J ∪ Q) hd (A := ∅) (by simp) _ _ he h₂ (by simp),
    density_on ν X J hd (A := ∅) (by simp) _ _ h₁ h₂ (by simp)]

theorem good_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) (hq : Q ⊆ U \ J) (v : ℝ) :
    On J D A fun p => Good ν X U J D A p j Q v := by
  intro p q h₁ h₂ h₃
  simp only [Good,deviation_on ν X hd ha hq _ _ h₁ h₂ h₃,
    innovation_on ν X J hd ha hj _ _ _ h₁ h₂ h₃]

def bad (U J : Finset Site) (D : Finset White.Tag) (A : Finset Tag) (j : Tag)
    (Q : Finset Site) (v : ℝ) : Set Sample :=
  {p | ¬ Good ν X U J D A p j Q v}

theorem bad_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) (hq : Q ⊆ U \ J) (v : ℝ) :
    On J D A fun p => p ∈ bad ν X U J D A j Q v :=
  fun p q h₁ h₂ h₃ => congrArg Not (good_on ν X hd ha hj hq v p q h₁ h₂ h₃)

theorem measurableSet_bad (D : Finset White.Tag) (A : Finset Tag) (j : Tag)
    (hq : Q ⊆ U \ J) (v : ℝ) :
    MeasurableSet (bad ν X U J D A j Q v) :=
  (measurableSet_good ν X D A j hq).compl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
