module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Definition
public import ONModel3D.StatisticalMechanics.Window
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# A fixed middle wall in an expanding punctured volume

The window density depends continuously on the ambient law. This gives
a bounded positive density for a change of volume and permits the limit
of an event bound on the wall without assuming continuity of the event.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Fourth

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Finset Site}
    {X : Observable}

def pull (S : Finset Site) (X : Observable) (η : Pattern 2 S) : ℝ :=
  X (fillRegion S (exterior 0) η)

theorem measurable_pull (hX : Measurable X) : Measurable (pull S X) :=
  hX.comp (continuous_fill S (exterior 0)).measurable

theorem pull_eq (h : DependsOn X (S : Set Site)) (σ : SpinConfiguration 2) :
    pull S X (fun i => σ i.val) = X σ := by
  refine h fun x hx => ?_
  rw [fillRegion, dite_eq_left (show x ∈ S from hx)]

def ratio (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2)) : Observable :=
  fun σ =>
    windowDensity 2 S (betaChi, μ) (fun i => σ i.val) /
      windowDensity 2 S (betaChi, ν) (fun i => σ i.val)

theorem ratio_continuous (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (ratio S ν μ) := by
  have hh : Continuous (fun σ : SpinConfiguration 2 => fun i : ↥S => σ i.val) :=
    continuous_pi fun i => continuous_apply _
  exact (((windowDensity 2 S) (betaChi, μ)).continuous.comp hh).div
    (((windowDensity 2 S) (betaChi, ν)).continuous.comp hh)
      (fun _ => (windowDensity_pos _ _ _).ne')

theorem ratio_pos (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2))
    (σ : SpinConfiguration 2) : 0 < ratio S ν μ σ :=
  div_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)

theorem ratio_support (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn (ratio S ν μ) (S : Set Site) := by
  intro σ τ h
  have e : (fun i : ↥S => σ i.val) = (fun i : ↥S => τ i.val) := funext fun i => h _ i.property
  rw [ratio, ratio, e]

theorem integral_site (hν : ResamplesWindow betaChi S ν) (hX : Measurable X)
    (hs : DependsOn X (S : Set Site)) :
    (∫ σ, X σ ∂ν.toMeasure) =
      ∫ η, pull S X η * windowDensity 2 S (betaChi, ν) η ∂reference 2 S := by
  simpa only [pull_eq hs] using (integral_window hν (measurable_pull hX))

theorem integral_ratio (hν : ResamplesWindow betaChi S ν) (hμ : ResamplesWindow betaChi S μ)
    (hX : Measurable X) (hs : DependsOn X (S : Set Site)) :
    (∫ σ, X σ * ratio S ν μ σ ∂ν.toMeasure) = ∫ σ, X σ ∂μ.toMeasure := by
  have hd : DependsOn (fun σ => X σ * ratio S ν μ σ) (S : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hs h) (ratio_support S ν μ h)
  rw [integral_site (X := fun σ => X σ * ratio S ν μ σ) hν (hX.mul (ratio_continuous _ _ _).measurable) hd, integral_site hμ hX hs]
  apply integral_congr_ae
  filter_upwards with η
  have he : (fun i : ↥S => fillRegion S (exterior 0) η i.val) = η := by
    funext i
    simp [fillRegion]
  simp only [pull, ratio, he, mul_assoc, div_mul_cancel₀ _ (windowDensity_pos _ _ _).ne']

end Fourth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
