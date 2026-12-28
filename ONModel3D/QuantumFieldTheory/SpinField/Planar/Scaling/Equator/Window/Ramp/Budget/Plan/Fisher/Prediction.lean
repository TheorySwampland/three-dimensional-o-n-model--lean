module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Square

/-! # Locality and integrability of the prediction error -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial
open Stress.Fixed.Construction.Posterior.Precision

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) {f : Channel.Field → ℝ}

theorem measurable_error (hf : Measurable f) :
    Measurable fun p : Magnetic.Sample => (f p.1.1 -
      ∫ σ, f σ ∂(Magnetic.state ν X U J D A p).toMeasure) ^ 2 := by
  have hm := hf.stronglyMeasurable.integral_kernel (κ := Magnetic.stateKernel ν X U J D A)
  exact ((hf.comp measurable_fst.fst).sub hm.measurable).pow_const _

theorem integrable_error (hf : Continuous f) :
    Integrable (fun p => (f p.1.1 -
      ∫ σ, f σ ∂(Magnetic.state ν X U J D A p).toMeasure) ^ 2) (Magnetic.law ν X A) := by
  obtain ⟨B, hb⟩ := compact_bound hf
  exact Integrable.of_bound (measurable_error ν X U J D A hf.measurable).aestronglyMeasurable
    ((B + B) ^ 2) (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
        (hb p.1.1) (abs_mean (Magnetic.state ν X U J D A p).toMeasure hb))) _)

variable {U D A}

theorem mean_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    Magnetic.On J D A (fun p => ∫ σ, f σ ∂(Magnetic.state ν X U J D A p).toMeasure) := by
  intro p q h₁ h₂ h₃
  dsimp only
  rw [Magnetic.state_average ν X U J D A p hf, Magnetic.state_average ν X U J D A q hf,
    Magnetic.density_on ν X J hd ha p q h₁ h₂ h₃]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun η => ?_))
  have he : ∀ i ∈ U, fillRegion (U \ J) p.1.1 η i = fillRegion (U \ J) q.1.1 η i := by
    intro i hi
    by_cases h : i ∈ J
    · simp [fillRegion, h, h₁ i h]
    · simp [fillRegion, hi, h]
  exact congrArg₂ (· * ·) (Magnetic.weight_on ν X hd ha
    (Magnetic.fill (U \ J) (p,η)) (Magnetic.fill (U \ J) (q,η)) he h₂ h₃) (hl he)

theorem error_on (hj : J ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    Magnetic.On U D A (fun p => (f p.1.1 -
      ∫ σ, f σ ∂(Magnetic.state ν X U J D A p).toMeasure) ^ 2) := by
  intro p q h₁ h₂ h₃
  dsimp only
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) (hl h₁)
    (mean_on ν X J hd ha hf hl p q (fun i hi => h₁ i (hj hi)) h₂ h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end
