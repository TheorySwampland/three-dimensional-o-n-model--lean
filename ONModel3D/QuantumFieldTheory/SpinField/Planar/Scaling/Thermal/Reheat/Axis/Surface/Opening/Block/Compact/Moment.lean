module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Moment.Order
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! The positive-part comparison transfers product domination
to the exact density. Integrating each factor once suffices for
a uniform three-halves moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open Recovery.Block.Compact (Moment)
open Recovery.Block.Compact.Wall (Edge integral)
local notation "Ω" => SpinConfiguration 2
variable {β : ℝ} {ν η θ : ProbabilityMeasure Ω} {A D : Finset Site} {K : Ω × Ω → ℝ} {C : ℝ}

theorem dominated (hK : Edge ν A D K)
    (ha : ResamplesWindow β A ν)
    (hb : ResamplesWindow β (neighborhood D \ D) ν)
    (hη : ResamplesWindow β A η)
    (hθ : ResamplesWindow β (neighborhood D \ D) θ)
    (hu : ∀ F : Ω → Ω → ℝ, Continuous F.uncurry → (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) ((neighborhood D \ D : Finset Site) : Set Site)) →
      (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure) :
    ∀ᵐ q ∂ν.toMeasure.prod ν.toMeasure,
      K q ≤ C * (ratio β A ν η q.1 * ratio β (neighborhood D \ D) ν θ q.2) := by
  let B := neighborhood D \ D
  let L (q : Ω × Ω) := C * (ratio β A ν η q.1 * ratio β B ν θ q.2)
  let P (q : Ω × Ω) := max (K q - L q) 0
  have hl : Continuous L := continuous_const.mul
    (((ratio_continuous β A ν η).comp continuous_fst).mul
      ((ratio_continuous β B ν θ).comp continuous_snd))
  have hp : Continuous P := (hK.continuous.sub hl).max continuous_const
  have hn (q) : 0 ≤ P q := le_max_right _ _
  have h₁ (τ) : DependsOn (fun σ => P (σ,τ)) (A : Set Site) := by
    intro σ σ' he
    dsimp only [P,L]
    rw [show K (σ,τ) = K (σ',τ) from hK.left τ he, ratio_support β A ν η he]
  have h₂ (σ) : DependsOn (fun τ => P (σ,τ)) (B : Set Site) := by
    intro τ τ' he
    dsimp only [P,L]
    rw [show K (σ,τ) = K (σ,τ') from hK.right σ he, ratio_support β B ν θ he]
  refine Recovery.Block.Compact.Wall.order _ hK.continuous hl ?_
  have hh := hu (Function.curry P) hp (fun _ _ => hn _) h₁ h₂
  change (∫ σ, P (σ,σ) ∂ν.toMeasure) ≤ C *
    ∫ σ, ∫ τ, P (σ,τ) ∂θ.toMeasure ∂η.toMeasure at hh
  rw [integral hK.joint hp hn h₁ h₂, ratio_pair ha hb hη hθ hp h₁ h₂,
    ← integral_const_mul] at hh
  simp only [← mul_assoc] at hh
  simpa only [L,P,B,← mul_assoc] using hh

theorem moment (hν : IsFreeBoundaryState β ν) (hK : Edge ν A D K) (hC : 1 ≤ C)
    (h : A ⊆ D) (η θ : ProbabilityMeasure Ω)
    (hη : ResamplesWindow β A η) (hθ : ResamplesWindow β (neighborhood D \ D) θ)
    (hu : ∀ F : Ω → Ω → ℝ, Continuous F.uncurry → (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) ((neighborhood D \ D : Finset Site) : Set Site)) →
      (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure) :
    Moment ν.toMeasure K C := by
  have hg := free_isGibbs hν
  have ha := (inRegion_of_gibbs hg D A h).window
  have hb := resamplesWindow_of_gibbs hg (neighborhood D \ D)
  exact hK.product_moment hC (ratio_continuous β _ _ _) (ratio_continuous β _ _ _)
    (fun _ => (ratio_pos ..).le) (fun _ => (ratio_pos ..).le)
    (ratio_mean ha hη) (ratio_mean hb hθ) (dominated hK ha hb hη hθ hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
