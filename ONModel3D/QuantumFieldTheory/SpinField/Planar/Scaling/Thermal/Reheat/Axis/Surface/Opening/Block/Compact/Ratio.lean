module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Compose.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Window
import Mathlib.Tactic.Ring

/-! Change the two auxiliary window laws back to the
physical free state at the very same temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact

open MeasureTheory StatisticalMechanics Stress.Fixed
open Stress.Fixed.Gap.Fourth (pull measurable_pull pull_eq)
local notation "Ω" => SpinConfiguration 2
variable {β : ℝ} {ν μ η θ : ProbabilityMeasure Ω} {S A B : Finset Site}
    {X : Observable}

def ratio (β : ℝ) (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2)) : Observable :=
  fun σ =>
    windowDensity 2 S (β, μ) (fun i => σ i.val) /
      windowDensity 2 S (β, ν) (fun i => σ i.val)

theorem ratio_continuous (β : ℝ) (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (ratio β S ν μ) := by
  have hh : Continuous (fun σ : SpinConfiguration 2 => fun i : ↥S => σ i.val) :=
    continuous_pi fun i => continuous_apply _
  exact (((windowDensity 2 S) (β, μ)).continuous.comp hh).div
    (((windowDensity 2 S) (β, ν)).continuous.comp hh)
      (fun _ => (windowDensity_pos _ _ _).ne')

theorem ratio_pos (β : ℝ) (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2))
    (σ : SpinConfiguration 2) : 0 < ratio β S ν μ σ :=
  div_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)

theorem ratio_support (β : ℝ) (S : Finset Site) (ν μ : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn (ratio β S ν μ) (S : Set Site) := by
  intro σ τ h
  have e : (fun i : ↥S => σ i.val) = (fun i : ↥S => τ i.val) := funext fun i => h _ i.property
  rw [ratio, ratio, e]

theorem integral_site (hν : ResamplesWindow β S ν) (hX : Measurable X)
    (hs : DependsOn X (S : Set Site)) :
    (∫ σ, X σ ∂ν.toMeasure) =
      ∫ η, pull S X η * windowDensity 2 S (β, ν) η ∂reference 2 S := by
  simpa only [pull_eq hs] using (integral_window hν (measurable_pull hX))

theorem integral_ratio (hν : ResamplesWindow β S ν) (hμ : ResamplesWindow β S μ)
    (hX : Measurable X) (hs : DependsOn X (S : Set Site)) :
    (∫ σ, X σ * ratio β S ν μ σ ∂ν.toMeasure) = ∫ σ, X σ ∂μ.toMeasure := by
  have hd : DependsOn (fun σ => X σ * ratio β S ν μ σ) (S : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hs h) (ratio_support β S ν μ h)
  rw [integral_site (X := fun σ => X σ * ratio β S ν μ σ) hν (hX.mul (ratio_continuous β _ _ _).measurable) hd, integral_site hμ hX hs]
  apply integral_congr_ae
  filter_upwards with η
  have he : (fun i : ↥S => fillRegion S (exterior 0) η i.val) = η := by
    funext i
    simp [fillRegion]
  simp only [pull, ratio, he, mul_assoc, div_mul_cancel₀ _ (windowDensity_pos _ _ _).ne']

theorem ratio_mean (hv : ResamplesWindow β A ν)
    (he : ResamplesWindow β A η) :
    (∫ σ, ratio β A ν η σ ∂ν.toMeasure) = 1 := by
  simpa using integral_ratio (X := fun _ => 1) hv he measurable_const (fun _ _ _ => rfl)

theorem ratio_pair (ha : ResamplesWindow β A ν) (hb : ResamplesWindow β B ν)
    (hη : ResamplesWindow β A η) (hθ : ResamplesWindow β B θ)
    {F : Ω × Ω → ℝ} (hc : Continuous F)
    (hl : ∀ τ, DependsOn (fun σ => F (σ,τ)) (A : Set Site))
    (hr : ∀ σ, DependsOn (fun τ => F (σ,τ)) (B : Set Site)) :
    (∫ σ, ∫ τ, F (σ,τ) ∂θ.toMeasure ∂η.toMeasure) =
    ∫ q, ratio β A ν η q.1 * ratio β B ν θ q.2 * F q ∂ν.toMeasure.prod ν.toMeasure := by
  let P (σ : Ω) := ∫ τ, F (σ,τ) ∂θ.toMeasure
  have hp : Measurable P := hc.stronglyMeasurable.integral_prod_right'.measurable
  have hd : DependsOn P (A : Set Site) := by
    intro σ σ' h
    exact integral_congr_ae (.of_forall fun τ => hl τ h)
  have hq : Continuous (fun q : Ω × Ω => ratio β A ν η q.1 * ratio β B ν θ q.2 * F q) :=
    (((ratio_continuous β A ν η).comp continuous_fst).mul
      ((ratio_continuous β B ν θ).comp continuous_snd)).mul hc
  rw [integral_prod _ (hq.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine (integral_ratio ha hη hp hd).symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only [P]
  rw [← integral_ratio (X := fun τ => F (σ,τ)) hb hθ (continuous_curry σ hc).measurable (hr σ),
    ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun τ => by dsimp only; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
end
