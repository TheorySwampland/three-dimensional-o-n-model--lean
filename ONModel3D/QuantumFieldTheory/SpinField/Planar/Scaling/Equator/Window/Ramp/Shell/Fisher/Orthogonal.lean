module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Reference
import Mathlib.Tactic.Ring

/-! Resampling with extra pins fixes both conditional means. The
drop in mean squared error is exactly their squared difference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic
open Budget.Plan.Fisher (measurable_error integrable_error mean_on error_on)
open Stress.Fixed.Construction.Posterior.Precision (square_shift)
open NonGaussian (betaChi)

variable {U J V : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ) {f : Channel.Field → ℝ}

theorem resampled_square (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ V) (hv : V ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Continuous f) (hl : DependsOn f (U : Set Site)) :
    let F := fun p => ∫ σ, f σ ∂(state ν X U J D A p).toMeasure
    Integrable (fun p => ∫ σ, (f σ - F p)^2 ∂(state ν X U V D A p).toMeasure)
      (Magnetic.law ν X A) ∧
      (∫ p, ∫ σ, (f σ - F p)^2 ∂(state ν X U V D A p).toMeasure ∂Magnetic.law ν X A) =
        ∫ p, (f p.1.1 - F p)^2 ∂Magnetic.law ν X A := by
  intro F
  let k := fun p : Sample => (f p.1.1 - F p)^2
  have hm : Measurable k := measurable_error ν X U J D A hf.measurable
  have ho : On U D A k := error_on ν X J (hj.trans hv) hd ha hf.measurable hl
  have he (p : Sample) :
      (∫ σ, (f σ - F p)^2 ∂(state ν X U V D A p).toMeasure) =
        ∫ σ, k (replaceState (p,σ)) ∂(state ν X U V D A p).toMeasure := by
    have h₁ : Measurable fun σ => (f σ - F p)^2 := (hf.measurable.sub measurable_const).pow_const _
    have h₂ : Measurable fun σ => k (replaceState (p,σ)) :=
      hm.comp (measurable_replaceState.comp measurable_prodMk_left)
    rw [integral_state _ _ _ _ _ _ _ h₁,integral_state _ _ _ _ _ _ _ h₂]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have hF : F (replaceState (p,fillRegion (U \ V) p.1.1 η)) = F p :=
      mean_on ν X J hd ha hf.measurable hl _ _
        (fun i hi => replace_spins U V p η i (hj hi)) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [k,hF]
    rfl
  simp_rw [he]
  exact sample_integral X hν hv hd ha hm ho (integrable_error ν X U J D A hf)

theorem error_drop (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ V) (hv : V ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Continuous f) (hl : DependsOn f (U : Set Site)) :
    let F := fun J p => ∫ σ, f σ ∂(state ν X U J D A p).toMeasure
    (∫ p, (f p.1.1 - F J p)^2 ∂Magnetic.law ν X A) -
      (∫ p, (f p.1.1 - F V p)^2 ∂Magnetic.law ν X A) =
      ∫ p, (F V p - F J p)^2 ∂Magnetic.law ν X A := by
  intro F
  obtain ⟨h₁,e₁⟩ := resampled_square X hν hj hv hd ha hf hl
  obtain ⟨h₂,e₂⟩ := resampled_square X hν (Subset.refl V) hv hd ha hf hl
  dsimp only at e₁ e₂
  unfold F
  rw [← e₁,← e₂,← integral_sub h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hi := hf.integrable_of_hasCompactSupport (μ := (state ν X U V D A p).toMeasure)
    (.of_compactSpace _)
  have hs := (hf.pow 2).integrable_of_hasCompactSupport (μ := (state ν X U V D A p).toMeasure)
    (.of_compactSpace _)
  simp only [square_shift hi hs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
