module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Compose.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Window
import Mathlib.Tactic.Ring

/-! Change both local reference laws back to the same physical state.
The two factors retain the respective supports of the observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap.Fourth (ratio ratio_continuous ratio_pos integral_ratio)
local notation "Ω" => SpinConfiguration 2

variable {ν η θ : ProbabilityMeasure Ω} {A B : Finset Site}

theorem ratio_mean (hv : ResamplesWindow betaChi A ν)
    (he : ResamplesWindow betaChi A η) :
    (∫ σ, ratio A ν η σ ∂ν.toMeasure) = 1 := by
  simpa using integral_ratio (X := fun _ => 1) hv he measurable_const (fun _ _ _ => rfl)

theorem ratio_pair (ha : ResamplesWindow betaChi A ν) (hb : ResamplesWindow betaChi B ν)
    (hη : ResamplesWindow betaChi A η) (hθ : ResamplesWindow betaChi B θ)
    {F : Ω × Ω → ℝ} (hc : Continuous F)
    (hl : ∀ τ, DependsOn (fun σ => F (σ,τ)) (A : Set Site))
    (hr : ∀ σ, DependsOn (fun τ => F (σ,τ)) (B : Set Site)) :
    (∫ σ, ∫ τ, F (σ,τ) ∂θ.toMeasure ∂η.toMeasure) =
    ∫ q, ratio A ν η q.1 * ratio B ν θ q.2 * F q ∂ν.toMeasure.prod ν.toMeasure := by
  let P (σ : Ω) := ∫ τ, F (σ,τ) ∂θ.toMeasure
  have hp : Measurable P := hc.stronglyMeasurable.integral_prod_right'.measurable
  have hd : DependsOn P (A : Set Site) := by
    intro σ σ' h
    exact integral_congr_ae (.of_forall fun τ => hl τ h)
  have hq : Continuous (fun q : Ω × Ω => ratio A ν η q.1 * ratio B ν θ q.2 * F q) :=
    (((ratio_continuous A ν η).comp continuous_fst).mul
      ((ratio_continuous B ν θ).comp continuous_snd)).mul hc
  rw [integral_prod _ (hq.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine (integral_ratio ha hη hp hd).symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only [P]
  rw [← integral_ratio (X := fun τ => F (σ,τ)) hb hθ (continuous_curry σ hc).measurable (hr σ),
    ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun τ => by dsimp only; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
