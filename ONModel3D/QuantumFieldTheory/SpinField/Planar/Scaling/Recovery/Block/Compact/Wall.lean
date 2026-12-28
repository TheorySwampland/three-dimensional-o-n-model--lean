module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! A continuous density for the full exterior and the inner window.
Only the first layer of exterior spins affects its value. Both marginal
normalizations hold for every configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open LayerBridge.Exterior (read continuous_read continuous_ratio)
open NonGaussian (betaChi)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Cell (information)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {A D : Finset Site}

theorem kernel (hν : IsFreeBoundaryState betaChi ν) (h : A ⊆ D) :
    ∃ K : Ω × Ω → ℝ, Joint ν.toMeasure (information (A : Set Site))
      (information (D : Set Site)ᶜ) K ∧ Continuous K ∧
      (∀ τ, DependsOn (fun σ => K (σ,τ)) (A : Set Site)) ∧
      (∀ σ, DependsOn (fun τ => K (σ,τ)) ((neighborhood D \ D : Finset Site) : Set Site)) ∧
      (∀ σ, (∫ τ, K (σ,τ) ∂ν.toMeasure) = 1) ∧ ∀ τ, (∫ σ, K (σ,τ) ∂ν.toMeasure) = 1 := by
  let K (q : Ω × Ω) := channel betaChi ν D A q.2 (read A q.1)
  have hc : Continuous K := (continuous_ratio betaChi D A ν).comp
    (continuous_snd.prodMk ((continuous_read A).comp continuous_fst))
  have hl (τ) : DependsOn (fun σ => K (σ,τ)) (A : Set Site) := by
    intro σ σ' he
    exact congrArg (channel betaChi ν D A τ) (funext fun i => he _ i.property)
  have hr (σ) : DependsOn (fun τ => K (σ,τ)) ((neighborhood D \ D : Finset Site) : Set Site) :=
    fun _ _ he => channel_on_boundary betaChi ν h he (read A σ)
  have hg := inRegion_of_gibbs (free_isGibbs hν) D
  have hj : Joint ν.toMeasure (information (A : Set Site)) (information (D : Set Site)ᶜ) K :=
    ⟨measurable_pair hc.measurable hl
       (fun σ => (hr σ).mono fun _ hi => (Finset.mem_sdiff.mp hi).2),
      hc.integrable_of_hasCompactSupport (.of_compactSpace _),
      fun _ => (channel_pos ..).le, fun F hF _ => test hg h F hF⟩
  refine ⟨K,hj,hc,hl,hr,fun σ => Angle.channel_average (hg D le_rfl) (read A σ),?_⟩
  intro τ
  have he := channel_mass (hg A h).window h τ
  rw [base, integral_map (continuous_read _).measurable.aemeasurable
    (continuous_channel _ _ _ _ _).aestronglyMeasurable] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
