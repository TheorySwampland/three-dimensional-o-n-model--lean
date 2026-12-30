module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Compose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! Two separating layers give exact probability kernels
at the chosen temperature. Their rows and columns are normalized
against the same infinite-volume law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open LayerBridge.Exterior (read continuous_read continuous_ratio)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Recovery.Cell (information)

local notation "Ω" => SpinConfiguration 2
open Recovery.Block.Compact (Joint Represents)
open Recovery.Block.Compact.Wall (Edge measurable_pair test)
variable {ν : ProbabilityMeasure Ω} {A D E : Finset Site} {β : ℝ}

theorem kernel (hν : IsFreeBoundaryState β ν) (h : A ⊆ D) :
    ∃ K : Ω × Ω → ℝ, Joint ν.toMeasure (information (A : Set Site))
      (information (D : Set Site)ᶜ) K ∧ Continuous K ∧
      (∀ τ, DependsOn (fun σ => K (σ,τ)) (A : Set Site)) ∧
      (∀ σ, DependsOn (fun τ => K (σ,τ)) ((neighborhood D \ D : Finset Site) : Set Site)) ∧
      (∀ σ, (∫ τ, K (σ,τ) ∂ν.toMeasure) = 1) ∧ ∀ τ, (∫ σ, K (σ,τ) ∂ν.toMeasure) = 1 := by
  let K (q : Ω × Ω) := channel β ν D A q.2 (read A q.1)
  have hc : Continuous K := (continuous_ratio β D A ν).comp
    (continuous_snd.prodMk ((continuous_read A).comp continuous_fst))
  have hl (τ) : DependsOn (fun σ => K (σ,τ)) (A : Set Site) := by
    intro σ σ' he
    exact congrArg (channel β ν D A τ) (funext fun i => he _ i.property)
  have hr (σ) : DependsOn (fun τ => K (σ,τ)) ((neighborhood D \ D : Finset Site) : Set Site) :=
    fun _ _ he => channel_on_boundary β ν h he (read A σ)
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

theorem edge (hν : IsFreeBoundaryState β ν) (h : A ⊆ D) : ∃ K, Edge ν A D K := by
  obtain ⟨K,hK,hc,ha,hb,h₁,h₂⟩ := kernel hν h
  exact ⟨K,hK,hc,ha,hb,h₁,h₂⟩

theorem package (hν : IsFreeBoundaryState β ν) (hav : A ⊆ D)
    (hde : D ⊆ E) (hhe : neighborhood D \ D ⊆ E) :
    ∃ K R, Edge ν A D K ∧ Edge ν (neighborhood D \ D) E R ∧
      Represents ν.toMeasure (information (A : Set Site)) (information (E : Set Site)ᶜ)
        (fun q => ∫ ω, K (q.1,ω) * R (ω,q.2) ∂ν.toMeasure) := by
  obtain ⟨K,hK⟩ := edge hν hav
  obtain ⟨R,hR⟩ := edge hν hhe
  exact ⟨K,R,hK,hR,hK.compose hR hde⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
