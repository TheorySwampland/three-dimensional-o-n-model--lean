module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Extra

/-! On the spin window, posterior means and risks depend only on
the recorded history. The law used outside that window need not
have this property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics ProbabilityTheory
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (risk)

variable {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ) {K : Type} [Fintype K]
    {f : Channel.Field → ℝ} {S : K → Channel.Field → ℝ}

theorem filled_eq {p q : Sample} (h : ∀ i ∈ J, p.1.1 i = q.1.1 i)
    (η : Pattern 2 (U \ J)) (i : Site) (hi : i ∈ U) :
    fillRegion (U \ J) p.1.1 η i = fillRegion (U \ J) q.1.1 η i := by
  by_cases hj : i ∈ J
  · simp [fillRegion,hj,h i hj]
  simp [fillRegion,hj,hi]

theorem hidden_on (J : Finset Site) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On J D A (hidden ν X U J D A) := by
  intro p q h₁ h₂ h₃
  have h : Magnetic.posterior ν X U J D A p = Magnetic.posterior ν X U J D A q := by
    funext η
    rw [Magnetic.posterior,Magnetic.posterior,
      density_on ν X J hd ha p q h₁ h₂ h₃]
    exact congrArg (· / _) (weight_on ν X hd ha _ _ (filled_eq h₁ η) h₂ h₃)
  exact Subtype.ext (congrArg (fun g : Pattern 2 (U \ J) → ℝ => (reference 2 (U \ J)).withDensity
    (fun η => ENNReal.ofReal (g η))) h)

theorem risk_on (J : Finset Site) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hs : ∀ j, Measurable (S j)) (hu : ∀ j, DependsOn (S j) (U : Set Site))
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    On J D A (fun p => risk (state ν X U J D A p) S f) := by
  intro p q h₁ h₂ h₃
  have he : f ∘ fillRegion (U \ J) p.1.1 = f ∘ fillRegion (U \ J) q.1.1 :=
    funext fun η => hl (filled_eq h₁ η)
  have hw : (fun j => S j ∘ fillRegion (U \ J) p.1.1) =
      fun j => S j ∘ fillRegion (U \ J) q.1.1 :=
    funext fun j => funext fun η => hu j (filled_eq h₁ η)
  simp only [state]
  rw [risk_image _ (continuous_fill _ _).measurable hs hf,
    risk_image _ (continuous_fill _ _).measurable hs hf,
    hidden_on ν X J hd ha p q h₁ h₂ h₃,he,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
