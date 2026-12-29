module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace

/-! Resampling inside a parent with the exterior outcomes fixed.
The law may carry an unnormalized weight from earlier answers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

def update (β : ℝ) (D : Finset Site) (q : Ω → ℝ) (σ : Ω) :=
  ∫ τ, q τ ∂(updateLaw β D σ).toMeasure

/-- Invariance under the indicated heat bath for finite, possibly zero, laws. -/
def Stable (β : ℝ) (D : Finset Site) (μ : Measure Ω) : Prop :=
  ∀ ⦃q : Ω → ℝ⦄ ⦃B : ℝ⦄, Test q B → (∫ σ, q σ ∂μ) = ∫ σ, update β D q σ ∂μ

variable {β : ℝ} {D L A C : Finset Site} {ν : ProbabilityMeasure Ω}
    {q f : Ω → ℝ} {B H : ℝ} {μ : Measure Ω}

theorem stable (hu : Updates β D ν) : Stable β D ν.toMeasure :=
  fun _ _ hq => hu.integral (hq.integrable _)

theorem update_test (β : ℝ) (D : Finset Site) (hq : Test q B) : Test (update β D q) B :=
  hq.averaged (specification 2 β D)

theorem update_mul (β : ℝ) (hf : Measurable f) (hof : DependsOn f (D : Set Site)ᶜ)
    (hq : Measurable q) (σ : Ω) :
    update β D (fun τ => f τ * q τ) σ = f σ * update β D q σ := by
  unfold update updateLaw volumeLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill D σ).measurable.aemeasurable (show Measurable (fun τ => f τ * q τ) from hf.mul hq).aestronglyMeasurable,
    integral_map (continuous_fill D σ).measurable.aemeasurable hq.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  exact congrArg (· * q (fillRegion D σ η)) (hof fun i hi =>
    by simp [fillRegion, show i ∉ D from hi])

theorem Stable.pair (hu : Stable β D μ) (hf : Test f H)
    (hof : DependsOn f (D : Set Site)ᶜ) (hq : Test q B) :
    (∫ σ, f σ * q σ ∂μ) = ∫ σ, f σ * update β D q σ ∂μ := by
  rw [hu (hf.mul hq)]
  exact integral_congr_ae (ae_of_all _ (update_mul β hf.1 hof hq.1))

theorem Stable.weight (hu : Stable β D μ) (hf : Test f H) (hn : ∀ σ, 0 ≤ f σ)
    (hof : DependsOn f (D : Set Site)ᶜ) :
    Stable β D (μ.withDensity fun σ => ENNReal.ofReal (f σ)) := by
  intro q B hq
  simp only [integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  exact hu.pair hf hof hq

/-- The exact channel formula also holds for the measurable decisions
of the posterior problem. -/
theorem update_channel (hν : ResamplesWindow β A ν) (ha : A ⊆ D)
    (hl : Disjoint L D) (hq : Measurable q) (ho : DependsOn q (↑(L ∪ A) : Set Site))
    (σ : Ω) :
    update β D q σ =
      ∫ y, q (fillRegion A σ y) * channel β ν D A σ y ∂base ν A := by
  let F := fun y => q (fillRegion A σ y)
  have hm : Measurable F := hq.comp (continuous_fill A σ).measurable
  have hc : Measurable (fun y => F y * channel β ν D A σ y) := hm.mul (continuous_channel β ν D A σ).measurable
  have he : update β D q σ = ∫ τ, F (read A τ) ∂(updateLaw β D σ).toMeasure := by
    have hm' : Measurable (fun τ => F (read A τ)) := hm.comp (continuous_read A).measurable
    unfold update updateLaw volumeLaw
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_fill D σ).measurable.aemeasurable hq.aestronglyMeasurable,
      integral_map (continuous_fill D σ).measurable.aemeasurable hm'.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun η => ho ?_)
    intro i hi
    by_cases h : i ∈ A
    · simp [fillRegion, LayerBridge.Exterior.read, h]
    have h' := Finset.disjoint_left.mp hl
      ((Finset.mem_union.mp hi).resolve_right h)
    simp [fillRegion, h, h']
  erw [he, integral_map (continuous_read _).measurable.aemeasurable hc.aestronglyMeasurable,
    integral_window (updates_kernel β ha σ).window hm, integral_window hν hc]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [channel,ratio,mul_assoc,div_mul_cancel₀ _ (windowDensity_pos β ν y).ne']

theorem update_local (hν : ResamplesWindow β A ν) (ha : A ⊆ D)
    (hl : Disjoint L D) (hc : neighborhood D \ D ⊆ C)
    (hq : Measurable q) (ho : DependsOn q (↑(L ∪ A) : Set Site)) :
    DependsOn (update β D q) (↑(L ∪ C) : Set Site) := by
  intro σ τ he
  rw [update_channel hν ha hl hq ho,update_channel hν ha hl hq ho]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [channel_on_boundary β ν ha (fun i hi => he i (Finset.mem_union_right _ (hc hi))) y]
  apply congrArg (· * _)
  apply ho
  intro i hi
  by_cases h : i ∈ A
  · simp [fillRegion,h]
  simp [fillRegion,h,he i (Finset.mem_union_left _ ((Finset.mem_union.mp hi).resolve_right h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
end
