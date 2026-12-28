module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import Mathlib.Tactic.Ring

/-! Factor a fully surrounded spin region out of an ambient density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open LayerBridge.Surface (InRegion)
variable {η : Channel.State} {T : Finset Site} {f g : Channel.Field → ℝ}

theorem update_density (T : Finset Site) (σ : Channel.Field) (hf : Continuous f) :
    (∫ τ, f τ ∂(updateLaw betaChi T σ).toMeasure) =
      ∫ z, f (fillRegion T σ z) * conditionalDensity betaChi T σ z ∂reference 2 T := by
  have he := integral_updateLaw betaChi T σ (⟨f,hf⟩ : C(Channel.Field,ℝ))
  change (∫ τ, f τ ∂(updateLaw betaChi T σ).toMeasure) = _ at he
  rw [he]
  simp only [resample,finiteExpectation,conditionalDensity,← mul_div_assoc,integral_div]
  rfl

private theorem actual_fill (hη : InRegion betaChi U η) (ht : T ⊆ U)
    (hn : neighborhood T ⊆ U) (σ : Channel.Field) (z : Pattern 2 T) :
    actual η U (fillRegion T σ z) =
      actual η (U \ T) σ * conditionalDensity betaChi T σ z := by
  have hd : neighborhood (U \ (U \ T)) ⊆ U := by rwa [Finset.sdiff_sdiff_eq_self ht]
  have he : read (U \ T) (fillRegion T σ z) = read (U \ T) σ := by
    funext i
    simp [LayerBridge.Exterior.read,fillRegion,(mem_sdiff.mp i.property).2]
  rw [Shell.factor hη (Subset.refl U) sdiff_subset hd,Finset.sdiff_sdiff_eq_self ht,
    Layer.density_fill]
  simp only [actual,he]

theorem mass_fixed (hη : InRegion betaChi U η) (ht : T ⊆ U)
    (hn : neighborhood T ⊆ U) (X : ℝ) (q : Sample) (hf : Continuous f) :
    Magnetic.mass η X U (U \ T) ∅ ∅ q f = actual η (U \ T) q.1.1 *
      ∫ σ, f σ ∂(updateLaw betaChi T q.1.1).toMeasure := by
  rw [Magnetic.mass,Finset.sdiff_sdiff_eq_self ht,Directional.prior,update_density T q.1.1 hf,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [Magnetic.weight,White.weight,Magnetic.factor,sum_empty,prod_empty,
      Real.exp_zero,mul_one,actual_fill hη ht hn]
    ring)

theorem update_on (σ τ : Channel.Field) (h : ∀ i ∈ neighborhood T \ T, σ i = τ i)
    (z : Pattern 2 T) : conditionalDensity betaChi T σ z = conditionalDensity betaChi T τ z := by
  have he : ∀ i ∈ neighborhood T, fillRegion T σ z i = fillRegion T τ z i := by
    intro i hi
    by_cases hx : i ∈ T
    · simp [fillRegion,hx]
    simp [fillRegion,hx,h i (mem_sdiff.mpr ⟨hi,hx⟩)]
  have hw := funext (PhaseDiagram.weight_eq_of_neighborhood he betaChi)
  rw [← Layer.density_fill, ← Layer.density_fill]
  simp only [Layer.density,Layer.fill_read,conditionalDensity,hw]

theorem update_inside (σ τ : Channel.Field) (h : ∀ i ∈ neighborhood T \ T, σ i = τ i)
    (hf : Continuous f) (hs : ∀ ξ ζ, (∀ i ∈ T, ξ i = ζ i) → f ξ = f ζ) :
    (∫ ξ, f ξ ∂(updateLaw betaChi T σ).toMeasure) =
      ∫ ξ, f ξ ∂(updateLaw betaChi T τ).toMeasure := by
  rw [update_density T σ hf,update_density T τ hf]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [update_on σ τ h,hs (fillRegion T σ z) (fillRegion T τ z)
    (fun i hi => by simp [fillRegion,hi])]

theorem update_outside (σ : Channel.Field)
    (hf : Continuous f) (hg : Continuous g) (ho : ∀ ξ ζ, (∀ i ∉ T, ξ i = ζ i) → g ξ = g ζ) :
    (∫ ξ, f ξ * g ξ ∂(updateLaw betaChi T σ).toMeasure) =
      (∫ ξ, f ξ ∂(updateLaw betaChi T σ).toMeasure) * g σ := by
  rw [update_density (f := fun ξ => f ξ * g ξ) T σ (hf.mul hg),update_density T σ hf,← integral_mul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [ho (fillRegion T σ z) σ (fun i hi => by simp [fillRegion,hi])]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
