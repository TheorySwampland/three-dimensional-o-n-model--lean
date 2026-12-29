module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Root
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel

/-! A weighted half-integer moment passes through a Gibbs update
when the weight only reads the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Displacement

local notation "Ω" => SpinConfiguration 2

variable {D : Finset Site} {β : ℝ} {μ : ProbabilityMeasure Ω} {k : ℕ}
    {F G W : Ω → ℝ}

private theorem fixed (β : ℝ) (D : Finset Site) (hF : Continuous F)
    (hW : Continuous W) (ho : DependsOn W (D : Set Site)ᶜ) (σ : Ω) :
    (∫ τ, F τ * W τ ∂(updateLaw β D σ).toMeasure) =
      (∫ τ, F τ ∂(updateLaw β D σ).toMeasure) * W σ := by
  let f : C(Ω,ℝ) := ⟨F,hF⟩
  let w : C(Ω,ℝ) := ⟨W,hW⟩
  refine (integral_updateLaw β D σ (f*w)).trans ?_
  have he (τ : Ω) (η : Pattern 2 D) : w (fillRegion D τ η) = w τ :=
    ho (fun x hx => by simp [fillRegion,show x ∉ D from hx])
  exact (ExternalField.resample_mul_exterior β D f w he σ).trans
    (congrArg (· * W σ) (integral_updateLaw β D σ f).symm)

theorem weighted (hu : Updates β D μ) (hk : 2 ≤ k) (hf : Continuous F)
    (hg : Continuous G) (hw : Continuous W) (hn : ∀ σ, 0 ≤ G σ)
    (hp : ∀ σ, 0 ≤ W σ) (ho : DependsOn W (D : Set Site)ᶜ)
    (he : ∀ σ, F σ ≤ ∫ τ, G τ ∂(updateLaw β D σ).toMeasure) :
    (∫ σ, (Real.sqrt (F σ))^k * W σ ∂μ.toMeasure) ≤
      ∫ σ, (Real.sqrt (G σ))^k * W σ ∂μ.toMeasure := by
  have hc : Continuous fun τ => (Real.sqrt (G τ))^k := hg.sqrt.pow k
  have hi : Integrable (fun τ => (Real.sqrt (G τ))^k * W τ) μ.toMeasure := (hc.mul hw).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  rw [hu.integral hi]
  refine integral_mono (((hf.sqrt.pow k).mul hw).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hu.integrable hi) ?_
  intro σ
  dsimp only
  rw [fixed β D hc hw ho σ]
  refine mul_le_mul_of_nonneg_right ?_ (hp σ)
  have h := Posterior.power_mean hk (IsBoundedObservable.of_continuous hg)
    (updateLaw β D σ)
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt ((he σ).trans (le_abs_self _))) k).trans ?_
  simpa only [Posterior.power,abs_of_nonneg (hn _)] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
